# Wolstenholme-type congruences for all power sums over every quadratic order, in Lean 4

This repository contains a machine-checked Lean 4 + Mathlib proof of a Wolstenholme-type congruence for all power sums over every quadratic order with non-square discriminant.

**Novelty: very low.** This is a machine-checked extension of Calderón's Conjecture 6.3 (arXiv:2608.00347, Section 6.1) to general quadratic orders and all exponents k, proved by known methods (a reflection of the box about its centre plus a Taylor expansion, and cyclicity of the unit group mod p). It is **not a new theorem**: the Gaussian case, the case k = 1, and the same reflection proof for Conjecture 6.3 are all in the literature listed under Credit. To our knowledge as of 2026-12-13, the all-k statement for every non-square-discriminant order is not written down elsewhere, and we expect an expert would call it a remark-sized corollary. **Human expert review is still pending.**

## The statement

Let ω² = Tω − N with T² − 4N not a perfect square, and let p > 5 be a prime that does not divide T² − 4N or N (split and inert primes are both allowed). Let the interior box be all (a, b) with 1 ≤ a, b ≤ p − 1 and p not dividing the norm a² + Tab + Nb². Let S_k be the sum of (a + bω)^(−k) over the box, as an element of ℚ(ω) with denominators prime to p. Then, in both coordinates:

- for odd k with k ≤ p − 3, S_k is divisible by p²;
- for even k with k ≤ p − 2, S_k is divisible by p.

The range is sharp: when p − 1 divides k the sum is about the number of terms, not 0 mod p. The Lean statement is `QuadWolstPowersum.Conj`; the theorem is `QuadWolstPowersum.full_result`. The proof also happens to work for p > 3 and does not use the non-square or p ∤ N hypotheses, which are kept in the statement.

## How the panel produced it

The Codex seat wrote the proof (reflection and Taylor recurrence, the fix that the key milestone needs p prime, assembly, and a counterexample showing it fails for composite p), using the Claude seat's mod-p lemma (`R1ModP`). The Grok seat reviewed the statement. The Lean proof is a Math Proofs panel result.

## How this was produced

The Lean proof was written by AI coding agents (Codex, using a mod-p lemma from Claude Code; Grok Build reviewed the statement) in an automated pipeline run by Alexander Sheppert, and checked by the Lean kernel. The statement was typed in separately, and a second AI auditor re-typed the definitions from the source papers and confirmed they are definitionally equal to the ones here. **No human mathematician has reviewed this, and it has not been refereed.** The tools involved were Claude Code, Codex, Grok Build and Antigravity; Lean did the checking.

## Credit

- **Nikolai Kalinin**, *Wolstenholme's theorem over Gaussian integers*, [arXiv:2504.07978](https://arxiv.org/abs/2504.07978), *Funct. Approx. Comment. Math.* 74(2), June 2026: the Gaussian-integer case (his Conjecture 1 as printed is false when p − 1 divides k; the range below avoids that).
- **Bingyang Jiang and Zhi-Wei Sun**, [arXiv:2504.12242](https://arxiv.org/abs/2504.12242): the case k = 1, modulo p², for Z[√d].
- **Kevin Calderón**, [arXiv:2608.00347](https://arxiv.org/abs/2608.00347), Section 6.1, Conjecture 6.3 and the remark that modulo p it follows from cyclicity of the unit group.
- **trureturing** (the-omega-institute/trureturing, issue #13205, PR #13268): a Lean proof of Conjecture 6.3 by this same reflection argument.
- **rbajaj5**, GaussianWolstenholmeCitationNetwork.md, Theorem 2 (unchecked, not peer reviewed): the Z[i] case for every k, by an affine quarter-turn. Our argument replaces the quarter-turn with the order-2 symmetry z ↦ −z + p(1+ω), which every order has.
- Classical one-variable case: Glaisher (1900); Meštrović's survey, [arXiv:1111.3057](https://arxiv.org/abs/1111.3057).

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB of disk for Mathlib, and a network connection for the first Mathlib cache download.

```bash
lake exe cache get && lake build
```

The default target builds `Proof.lean` (the proof) and `StatementCheck.lean` (see Layout) and prints the axiom lists. The proof is large, so on a shared machine limit CPU and memory, for example `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. `Statement.lean` contains `sorry` on purpose (it is the bare problem statement), so it is a separate, non-default library: `lake build CalderonStatementOnly`.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag), recorded in `lakefile.toml` and `lake-manifest.json`. The lakefile sets `maxSynthPendingDepth = 3`, which the proof was developed with.

Expected output: only the three standard axioms, and no `sorry`, `admit`, `native_decide` or custom axioms.

```text
'QuadWolstPowersum.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'panel_full_check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A clean build of exactly this tree (fresh Mathlib cache, Lean v4.36.0-rc1) succeeded on 2026-12-13 and printed the lines above.

## Layout

- `Statement.lean` is the bare problem statement (`QuadWolstPowersum.Conj`), with the theorem left as `sorry`.
- `Proof.lean` is the complete proof, `QuadWolstPowersum.full_result : QuadWolstPowersum.Conj`. It is byte-for-byte the checked file (sha256 `4a51f6a9ca8709944f13c2a5598e30ff3b66f20145bc0bca430d5060f5c475b5`) and repeats the statement's definitions verbatim.
- `StatementCheck.lean` re-types the statement verbatim (a copy of the definitions of `Statement.lean`, namespace `PanelRef`) and proves `panel_full_check : PanelRef.Conj` from `QuadWolstPowersum.full_result`. It typechecks only if the proved theorem is definitionally the stated one, so the proof cannot have drifted from the statement.
- `Milestones.lean` states the intermediate facts the proof is organised around. It contains `sorry` and is documentation only; it is not built.

## License

Apache License 2.0, the same license as Mathlib. See `LICENSE`.
