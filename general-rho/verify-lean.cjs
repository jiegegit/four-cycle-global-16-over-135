// Check both sources with an existing Mathlib build. No package installation is needed.
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const args = process.argv.slice(2);
if (args.length !== 2) {
  console.error('Usage: node verify-lean.cjs <mathlib4-checkout> <lean-executable>');
  process.exit(2);
}

const mathlib = path.resolve(args[0]);
const lean = path.resolve(args[1]);
const mathlibRevision = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842';

function outputOf(program, args) {
  const proc = spawnSync(program, args, { encoding: 'utf8' });
  if (proc.error) throw proc.error;
  if (proc.status !== 0) throw new Error(proc.stderr || `Command failed: ${program}`);
  return proc.stdout.trim();
}

const version = outputOf(lean, ['--version']);
console.log(version);
if (!/\bversion 4\.36\.0,/.test(version)) throw new Error('Lean 4.36.0 is required.');
const revision = outputOf('git', ['-C', mathlib, 'rev-parse', 'HEAD']);
console.log('Mathlib revision:', revision);
if (revision !== mathlibRevision) throw new Error('Mathlib v4.36.0 is required.');

const library = path.join('.lake', 'build', 'lib', 'lean');
const packages = path.join(mathlib, '.lake', 'packages');
const libraries = [path.join(mathlib, library)];
for (const name of fs.readdirSync(packages).sort()) {
  const builtPackage = path.join(packages, name, library);
  if (fs.existsSync(builtPackage)) libraries.push(builtPackage);
}
const env = { ...process.env, LEAN_PATH: libraries.join(path.delimiter) };
for (const file of ['Bridge.lean', 'Witness.lean']) {
  console.log('Checking', file);
  const result = spawnSync(lean, ['-DwarningAsError=true', path.join(__dirname, file)], {
    env,
    stdio: 'inherit',
  });
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
}
