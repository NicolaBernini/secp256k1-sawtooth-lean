# secp256k1 sawtooth identities in Lean

A Lean 4 formalization of the finite cyclic identities in EV_Trapper's **An Exact Endomorphism-Based Reduction of the Triple-Scalar Wiener-Norm Fourier Bound** (8 December 2026).

- [Research note (PDF)](https://evtrapper.com/secp256k1novelreduction)
- [Original announcement on X](https://x.com/EV_Trapper/status/2130224793311940799)
- [Public GLV scalar parameter in libsecp256k1](https://github.com/bitcoin-core/secp256k1/blob/master/src/scalar_impl.h)

## Scope

[Sawtooth.lean](Sawtooth.lean) checks Theorem 1 and the pointwise identities in sections 4 and 4.3. On nonzero inputs, the canonical residue sum is either the modulus or twice the modulus. The parity function is the sum of three centered sawtooth terms on the punctured domain; on the full domain the equality has two distinct forms:

- With parity extended by zero, the sawtooth sum needs no correction.
- With its original value of one at the origin, the sum requires a point-mass term.

The main lemmas work for an odd positive modulus and a multiplier satisfying the quadratic relation; primality is not assumed. The modular relation implies invertibility of the multiplier. The expressions are proved over the rationals, where these pointwise identities are exact, and instantiated at the published secp256k1 group order and scalar parameter. The arithmetic relation for that scalar is checked in Lean; the elliptic-curve endomorphism itself is not derived here.

This pilot does **not** formalize the discrete Fourier transform calculation, the numerical Wiener-norm bound, the prior comparison bound, or a claim about cryptographic security.

## Build

With Elan installed, from the repository root:

```sh
lake exe cache get
lake build
bash scripts/check-axioms.sh
```

The Lean toolchain and Mathlib commit are pinned. The axiom check permits only the standard foundational axioms and rejects declarations that depend on admitted proofs or additional axioms.

## License

Original code and documentation are licensed under [Apache-2.0](LICENSE). The cited research note and external source code remain under their respective terms.
