// Independent lower-bound certificate for m = max(q), using balanced integer packing.
// One cycle suffices after maximizing its adjacent-product sum over all orderings.
'use strict';
const assert = require('node:assert/strict');

const degree = 21;                   // H has degree ≤13, the multiplier adds 8.
const radix = degree + 1;            // Base of the monomial exponent code.
const hexWidth = 20;
const digitBase = 1n << BigInt(4 * hexWidth);
const one = 1n;
const exponentUnits = [1, radix, radix ** 2, radix ** 3];
const packedVariables = exponentUnits.map(power => digitBase ** BigInt(power));

function sum(values) {
  return values.reduce((a, b) => a + b, 0n);
}
function product(values) {
  return values.reduce((a, b) => a * b, 1n);
}

// With bound=true, replace every subtraction by addition. At all variables = 1
// this majorizes the coefficient l1 norm by the triangle/product inequalities.
function evaluate(variables, largerGap, bound) {
  const minus = bound ? (a, b) => a + b : (a, b) => a - b;
  const [a, u, v, w] = variables;
  const firstGap = largerGap === 'first' ? u + w : u;
  const lastGap = largerGap === 'last' ? u + w : w;
  const b = a + firstGap;
  const c = b + v;
  const m = c + lastGap;
  const L = m + one;                 // Normalize L − m = 1 by homogeneity.
  const cycle = [a, b, m, c];        // Opposite pairs (min, max), (middle two).
  const factors = cycle.map(x => L + x);
  const tripleSum = values => sum(values.map((_, i) =>
    product(values.filter((_, j) => j !== i))));
  const F = minus(L ** 4n, product(cycle));
  const U = product(factors);
  const adjacent = (a + m) * (b + c);
  // Sum of (1+p_i)/2 after going around the cycle once is N/F.
  const N = minus(minus(4n * L ** 4n, L ** 3n * sum(cycle))
                    + L ** 2n * adjacent, L * tripleSum(cycle));
  const numeratorD = 2n * minus(L * tripleSum(factors) * F, N * U);
  const W = sum(cycle.map((x, i) => minus(x, cycle[(i + 1) % 4]) ** 2n));
  const H = minus((L + m) ** 3n * (L ** 2n + m ** 2n) * numeratorD,
                  L ** 2n * W * F * U);
  // The second chart has negative coefficients before multiplication.
  // For a>0 and (u,v,w) nonzero the multiplier is strictly positive.
  return largerGap === 'last' ? H * (a * w + (u + v) ** 2n) ** 4n : H;
}

function expand(packed) {
  const sign = packed < 0n ? -1n : 1n;
  const hex = (sign * packed).toString(16);
  const coefficients = new Map();
  let carry = 0n;
  let key = 0;
  for (let end = hex.length; end > 0 || carry; end -= hexWidth, key++) {
    const chunk = end > 0 ? hex.slice(Math.max(0, end - hexWidth), end) : '0';
    let digit = BigInt('0x' + chunk) + carry;
    carry = digit >= digitBase / 2n ? 1n : 0n;
    digit -= carry * digitBase;
    if (digit !== 0n) coefficients.set(key, sign * digit);
  }
  return coefficients;
}

function exponents(key) {
  const powers = exponentUnits.map(unit => Math.floor(key / unit) % radix);
  assert(key < radix ** 4 && sum(powers.map(BigInt)) <= BigInt(degree));
  return powers;
}

for (const chart of ['first', 'last']) {
  const bound = evaluate([1n, 1n, 1n, 1n], chart, true);
  assert(2n * bound < digitBase, 'signed digit range insufficient');
  const coefficients = expand(evaluate(packedVariables, chart, false));
  for (const [key, value] of coefficients) {
    const powers = exponents(key);
    assert(value > 0n, 'negative coefficient ' + powers.join(',') + ' -> ' + value);
    assert(value <= bound);
  }
  // x0 is positive in the domain. Find for each independent gap a term
  // supported on that gap (with positive exponent) and, optionally, x0.
  const strict = [];
  for (let i = 1; i <= 3; i++) {
    const witness = [...coefficients].find(([key]) => {
      const powers = exponents(key);
      return powers[i] > 0 && powers.every((v, j) => j === 0 || j === i || v === 0);
    });
    assert(witness, 'missing strict term for gap ' + i);
    strict.push(witness[1] + '*[' + exponents(witness[0]).join(',') + ']');
  }
  console.log(chart + ': ' + coefficients.size + ' positive terms; l1 bound ' + bound
    + '; strict terms ' + strict.join(' '));
}
console.log('PASS: both gap charts for all real q with 0 < q_i <= max(q) < 1 and R(q) > 0.');
