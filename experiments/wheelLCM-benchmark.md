# LCM wheel benchmark
At W125 scale, t has approximately 700 bits. The standard primorial
through 409 has 553 bits; LCM(1..409) has 592 bits. Replacing the
primorial with the LCM retains all its small-prime divisibility and
adds powers, hence permitting more adjacent-multiple cofactor choices.
Eight seeded samples per wheel at the same scale, screening the
neighbor against primes 411..15000:
- Primorial: mean 784.125 candidates, range 583–1091.
- LCM: mean 1256.125 candidates, range 1143–1449.
- LCM times 2^15 3^6 5^3 7^2: mean 1289.625, range 1172–1476.
This is a candidate-generation benchmark, not a primality or Lean
verification; actual hit rate remains to be measured.
