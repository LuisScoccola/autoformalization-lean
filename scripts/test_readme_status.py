from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check_headline(root: Path, proved: str, status: str) -> None:
    subprocess.run([sys.executable, 'scripts/update_stats.py', 'Downstream'], cwd=root, check=True)
    index = next(line for line in (root / 'README.md').read_text().splitlines()
                 if line.startswith('| [Downstream]'))
    work = (root / 'Downstream/README.md').read_text().splitlines()
    headline = next(line for line in work if line.startswith('| Goal |'))
    module = '[Nested/Goal.lean](Nested/Goal.lean)'
    row = next(line for line in work if module in line)
    assert '_not imported by the root module_' not in row
    print(f'Index: {index}\nWork:  {headline}\nModule: {row}', flush=True)
    index_cells = [cell.strip() for cell in index.split('|')[1:-1]]
    headline_cells = [cell.strip() for cell in headline.split('|')[1:-1]]
    assert (index_cells[4], index_cells[5], headline_cells[2], headline_cells[3]) == (
        '0', proved, '0', status)


def main() -> None:
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        (root / 'scripts').mkdir()
        for script in ('update_stats.py', 'proof_stats.lean'):
            shutil.copyfile(ROOT / 'scripts' / script, root / 'scripts' / script)
        shutil.copyfile(ROOT / 'lean-toolchain', root / 'lean-toolchain')
        (root / 'lakefile.toml').write_text(
            'name = "readme_status_check"\n\n'
            '[[lean_lib]]\nname = "Upstream"\n\n'
            '[[lean_lib]]\nname = "Downstream"\n')
        (root / 'works.toml').write_text(
            '[Upstream]\n[Downstream]\n\n[[Downstream.main]]\n'
            'name = "Downstream.goal"\nlabel = "Goal"\n')
        upstream = root / 'Upstream.lean'
        upstream.write_text('import Lean\ntheorem Upstream.helper : True := by sorry\n')
        (root / 'Downstream.lean').write_text('import Downstream.Nested.Goal\n')
        (root / 'Downstream/Nested').mkdir(parents=True)
        (root / 'Downstream/Nested/Goal.lean').write_text(
            'import Upstream\ntheorem Downstream.goal : True := Upstream.helper\n')
        for path, blocks in [('README.md', ('projects',)),
                             ('Downstream/README.md', ('main', 'gaps', 'changes', 'stats'))]:
            (root / path).write_text(''.join(
                f'<!-- BEGIN GENERATED: {block} -->\n<!-- END GENERATED: {block} -->\n'
                for block in blocks))
        check_headline(root, '0/1', 'open (external `sorry`)')
        upstream.write_text('import Lean\ntheorem Upstream.helper : True := True.intro\n')
        check_headline(root, '1/1', '**proved**')


if __name__ == '__main__':
    main()
