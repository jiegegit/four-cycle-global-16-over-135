'use strict';

// Homogeneous polynomial certificate over Z. u_i is the i-th sorted gap.
// Degrees never exceed 13, so five base-16 digits encode monomial exponents
// without carries. All coefficients are BigInts; zero terms are omitted.
const one = new Map([[0, 1n]]);
const variable = i => new Map([[16 ** i, 1n]]);

function accumulate(result, exponent, value) {
  const sum = (result.get(exponent) ?? 0n) + value;
  if (sum === 0n) result.delete(exponent);
  else result.set(exponent, sum);
}

function add(...polynomials) {
  const result = new Map();
  for (const polynomial of polynomials)
    for (const [key, value] of polynomial) accumulate(result, key, value);
  return result;
}

function subtract(left, right) {
  const result = new Map(left);
  for (const [key, value] of right) accumulate(result, key, -value);
  return result;
}

function multiply(...polynomials) {
  let product = one;
  for (const polynomial of polynomials) {
    const next = new Map();
    for (const [a, u] of product)
      for (const [b, v] of polynomial) accumulate(next, a + b, u * v);
    product = next;
  }
  return product;
}

function build(order, largerGap, smallerGap) {
  const x = Array.from({length: 5}, (_, i) => variable(i));
  x[largerGap] = add(x[largerGap], x[smallerGap]);
  const L = add(...x);
  const A = order.map(rank => add(...x.slice(0, rank + 1)));
  const m = add(...x.slice(0, 4)); // m/L is max_i q_i.
  const P = A.map(a => add(L, a));
  const M = A.map(a => subtract(L, a));
  const F = subtract(multiply(L, L, L, L), multiply(...A));
  const U = multiply(...P);

  // Four substitutions into p_i = (1-q_i)-q_i p_(i+1).
  const B = A.map((_, i) => {
    const j = (i + 1) % 4, k = (i + 2) % 4, h = (i + 3) % 4;
    return subtract(add(multiply(L, L, L, M[i]), multiply(L, A[i], A[j], M[k])),
                    add(multiply(L, L, A[i], M[j]), multiply(A[i], A[j], A[k], M[h])));
  });
  const T = add(...M.map((a, i) => multiply(a, ...P.filter((_, j) => i !== j))));
  const W = add(...A.map((a, i) => {
    const d = subtract(a, A[(i + 1) % 4]);
    return multiply(d, d);
  }));

  const plusMax = add(L, m);
  const targetDen = multiply(plusMax, plusMax, plusMax, add(multiply(L, L), multiply(m, m)));
  const dNumerator = subtract(multiply(F, T), multiply(U, add(...B)));
  return subtract(multiply(targetDen, dNumerator), multiply(subtract(L, m), L, L, W, F, U));
}

function permutations(values) {
  if (!values.length) return [[]];
  return values.flatMap((v, i) =>
    permutations(values.filter((_, j) => i !== j)).map(tail => [v, ...tail]));
}

// (middle exponent, left exponent, left coefficient) in each AM-GM block.
// Hexadecimal digits, right to left, are the exponents of y0,...,y4.
// A block is a*y^u - n*y^k + b*y^v with u+v=2k and 4*a*b >= n^2.
// The two nonnegative end terms then dominate the middle term for every y>=0.
const blocks = [
  [0x0102a, 0x00049, 222n],   [0x0111a, 0x00229, 369n],
  [0x01129, 0x00238, 6749n],  [0x01039, 0x00058, 4244n],
  [0x01219, 0x00328, 1743n],  [0x01138, 0x00247, 55420n],
  [0x01048, 0x00067, 18387n], [0x01228, 0x00337, 23247n],
  [0x11029, 0x10048, 1298n],  [0x11119, 0x10228, 1807n],
  [0x01318, 0x00427, 2767n],  [0x11038, 0x10057, 6111n],
  [0x11128, 0x10237, 15157n], [0x01147, 0x00166, 36401n],
  [0x01057, 0x00076, 9532n],  [0x01237, 0x00346, 17693n],
];

function check(condition, message) {
  if (!condition) throw Error(message);
}

function digit(key, i) {
  return Math.floor(key / 16 ** i) % 16;
}

function degree(key) {
  return Array.from({length: 5}, (_, i) => digit(key, i)).reduce((a, b) => a + b, 0);
}

function removeBlocks(residual) {
  for (const [k, u, a] of blocks) {
    const v = 2 * k - u;
    check(v >= 0 && v < 16 ** 5, 'Right exponent out of range');
    for (let j = 0; j < 5; ++j)
      check(digit(u, j) + digit(v, j) === 2 * digit(k, j), 'Exponent mismatch');
    const n = -(residual.get(k) ?? 0n);
    check(n > 0n && a > 0n, 'Block does not match a negative term');
    const b = (n * n + 4n * a - 1n) / (4n * a);
    check(4n * a * b >= n * n, 'AM-GM coefficient test failed');
    check((residual.get(u) ?? 0n) >= a && (residual.get(v) ?? 0n) >= b,
          'Insufficient coefficients for AM-GM block');
    accumulate(residual, u, -a);
    accumulate(residual, v, -b);
    accumulate(residual, k, n);
  }
}

// Rotate one minimal coordinate to index 0. The remaining ranks have all
// six possible orders; equality of adjacent sorted coordinates is allowed.
let count = 0, totalBlocks = 0;
for (const tail of permutations([1, 2, 3])) {
  const order = [0, ...tail];
  for (const [a, b] of [[1, 3], [3, 1]]) {
    const H = build(order, a, b);
    for (const key of H.keys())
      check(key >= 0 && key < 16 ** 5 && degree(key) === 13, 'Homogeneity failed');
    const initialSize = H.size;
    const negativeCount = [...H.values()].filter(c => c < 0n).length;
    if (negativeCount) {
      check(negativeCount === blocks.length, 'Unexpected number of negative terms');
      removeBlocks(H);
      totalBlocks += blocks.length;
    }
    for (const c of H.values()) check(c > 0n, 'Residual has a nonpositive term');
    // R>0 entails some y_i>0, i=1,2,3. y4=1-max(q_i)>0 in normalized units.
    const strict = [1, 2, 3].map(i => H.get(3 * 16 ** i + 10 * 16 ** 4) ?? 0n);
    check(strict.every(c => c > 0n), 'Strict gap monomials missing');
    console.log('order=' + order.join('') + '  x' + a + '>=x' + b +
      '  terms=' + initialSize + '  blocks=' + negativeCount +
      '  positive_residual_terms=' + H.size + '  strict_coeffs=' + strict.join(','));
    count++;
  }
}
check(count === 12 && totalBlocks === 32, 'Incomplete chart verification');
console.log('PASS: checked 12 charts, 32 AM-GM blocks, strict gap terms on every chart.');
