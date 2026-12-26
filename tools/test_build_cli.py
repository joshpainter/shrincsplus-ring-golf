"""Check build.py argument handling without a Lean installation."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import unittest


class BuildCliTest(unittest.TestCase):
    def command(self, *args, version=None, optimized=False):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / 'tools').mkdir()
        shutil.copyfile(Path(__file__).with_name('build.py'), root / 'tools/build.py')
        (root / 'src').mkdir()
        for name in ('Uniform2754Roots', 'Other'):
            (root / 'src' / (name + '.lean')).write_text('')
        if version:
            lean = root / 'lean'
            lean.write_text('#!/bin/sh\n[ "$1" = --version ] || { : > compiled; exit 42; }\n'
                            f'echo "Lean (version {version}, test)"\n')
            lean.chmod(0o755)
        python = [sys.executable, '-B']
        if optimized:
            python.append('-O')
        result = subprocess.run(
            [*python, 'tools/build.py', *args], cwd=root,
            env={**os.environ, 'PATH': str(root)}, capture_output=True, text=True)
        self.assertFalse((root / 'compiled').exists(), 'unexpected compiler invocation')
        self.assertFalse((root / '.build').exists(), 'unexpected build cache')
        return result

    @unittest.skipUnless(os.name == 'posix', 'uses a shell fixture for lean --version')
    def test_exact_lean_release_required_even_with_python_optimization(self):
        pin = (Path(__file__).resolve().parents[1] / 'lean-toolchain').read_text().strip()
        release = pin.split(':v')[-1]
        for version, optimized in [(release + '0', False), (release + '-rc1', False), ('0.0.1', True)]:
            with self.subTest(version=version, optimized=optimized):
                result = self.command('Other', version=version, optimized=optimized)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('expected Lean ' + release, result.stderr)
                self.assertIn(version, result.stderr)
                self.assertNotIn('Traceback', result.stderr)

    def test_missing_lean_leaves_no_cache(self):
        result = self.command('Other')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('lean --version', result.stderr)
        self.assertNotIn('Traceback', result.stderr)

    def test_cached_local_module_cannot_satisfy_an_external_import(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for directory in ('tools', 'src/Sub', '.build/Sub', 'external/Sub'):
                (root / directory).mkdir(parents=True)
            shutil.copyfile(Path(__file__).with_name('build.py'), root / 'tools/build.py')
            (root / 'src/Root.lean').write_text('import Sub.Leaf\n')
            cached = root / '.build/Sub/Leaf.olean'
            cached.write_bytes(b'old local build')
            (root / 'external/Sub/Leaf.olean').touch()

            def run(path, *flags):
                return subprocess.run(
                    [sys.executable, '-B', 'tools/build.py', *flags, 'Root'], cwd=root,
                    env={**os.environ, 'PATH': str(root), 'LEAN_PATH': path},
                    capture_output=True, text=True)

            for path, flags in [('', ()), ('external', ()), ('.build', ('--check-imports',)),
                                ('external', ('--check-imports',))]:
                with self.subTest(path=path, flags=flags):
                    result = run(path, *flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('Sub.Leaf', result.stderr)
                    self.assertIn(str(cached.resolve()), result.stderr)
                    self.assertEqual(cached.read_bytes(), b'old local build')

            # Source-only modes stay independent of cache contents.
            self.assertEqual(run('', '--plan').returncode, 0)
            (root / 'src/Sub/Leaf.lean').touch()
            self.assertEqual(run('external', '--check-imports').returncode, 0)
            (root / 'src/Sub/Leaf.lean').unlink()
            cached.rename(cached.with_suffix('.saved'))
            self.assertEqual(run('external', '--check-imports').returncode, 0)

    def test_help_does_not_build(self):
        for flag in ('--help', '-h'):
            with self.subTest(flag=flag):
                result = self.command(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn('--plan', result.stdout)
                self.assertIn('--source-size', result.stdout)

    def test_unknown_options_do_not_build_or_print_a_plan(self):
        for args in [('--paln',), ('Other', '--pla'), ('--plan', '--typo')]:
            with self.subTest(args=args):
                result = self.command(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(args[-1], result.stderr)
                self.assertEqual(result.stdout, '')

    def test_plan_between_targets_keeps_both(self):
        result = self.command('Uniform2754Roots', '--plan', 'Other')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('2 modules, 0 external imports', result.stdout)
