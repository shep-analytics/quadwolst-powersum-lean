import Mathlib
/-! [MILESTONES FILE] Wolstenholme-type congruences for ALL POWER SUMS over EVERY quadratic order (Kalinin / Jiang–Sun setting).

Setting. T N : ℤ, ω² = T ω − N, discriminant D = T² − 4N NOT a square in ℤ, p a prime > 5 with p ∤ D (p unramified; split or inert both allowed)
and p ∤ N. Interior box I_p = {(a,b) : 1 ≤ a,b ≤ p−1, p ∤ N(a + bω)} with N(a+bω) = a² + T a b + N b².
S_k = Σ_{(a,b) ∈ I_p} (a + bω)^(−k) ∈ ℚ(ω), written as a coordinate pair (x,y) = x + yω; its denominators are prime to p.

Claim (sharp: numerically the valuation equals the bound in about 95% of random cases, never below; research/general_powersum_test.out, 4012 cases):
  * k odd,  1 ≤ k ≤ p−3 :  both coordinates of S_k are divisible by p²   (k = 1 is the Jiang–Sun theorem, arXiv:2504.12242, Thm 1.2);
  * k even, 2 ≤ k ≤ p−2 :  both coordinates of S_k are divisible by p.
(Beyond k = p−2 the claim is false in general: for (p−1) | k the sum is ≡ number of terms ≢ 0 mod p.)

Source. N. Kalinin, arXiv:2504.07978 (Gaussian case, Conj. 1 there, patterned 4,3,2,1 for Z[i]; refuted as printed for (p−1) | k, see
thatnealpatel/proofs WolstenholmeGaussianRefutation.lean) and B. Jiang & Z.-W. Sun, arXiv:2504.12242 (k = 1, general d, mod p²).
The all-k statement for general quadratic orders is, to our knowledge as of 2026-12-13, not written anywhere. -/

open Finset

namespace QuadWolstPowersum

/-- Product in ℚ(ω) on coordinate pairs, ω² = T ω − N. -/
def mul (T N : ℤ) (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 - N * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + T * (u.2 * v.2))

/-- Inverse in ℚ(ω): ((a + T b) − b ω) / (a² + T a b + N b²). -/
def inv (T N : ℤ) (u : ℚ × ℚ) : ℚ × ℚ :=
  ((u.1 + T * u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2), (-u.2) / (u.1 ^ 2 + T * u.1 * u.2 + N * u.2 ^ 2))

/-- q ∈ p^m ℤ_(p) for a rational q: zero or p-adic valuation at least m. -/
def PDvd (p m : ℕ) (q : ℚ) : Prop := q = 0 ∨ (m : ℤ) ≤ padicValRat p q

/-- (u)⁻ᵏ in ℚ(ω), by k-fold multiplication of the inverse. -/
def invPow (T N : ℤ) (u : ℚ × ℚ) (k : ℕ) : ℚ × ℚ :=
  (fun x => mul T N x (inv T N u))^[k] (1, 0)

/-- The interior box: 1 ≤ a,b ≤ p−1 with p ∤ a² + T a b + N b². -/
def interior (T N : ℤ) (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (p - 1)) ×ˢ (Finset.Icc 1 (p - 1))).filter
    (fun x => ¬ ((p : ℤ) ∣ (x.1 : ℤ) ^ 2 + T * x.1 * x.2 + N * (x.2 : ℤ) ^ 2))

/-- S_k = Σ over the interior box of (a + bω)⁻ᵏ, as a coordinate pair in ℚ(ω). -/
def S (T N : ℤ) (p k : ℕ) : ℚ × ℚ :=
  ∑ x ∈ interior T N p, invPow T N ((x.1 : ℚ), (x.2 : ℚ)) k

/-- Wolstenholme-type congruences for all power sums over every quadratic order with non-square discriminant. -/
def Conj : Prop :=
  ∀ (T N : ℤ) (p k : ℕ), p.Prime → 5 < p → ¬ IsSquare (T ^ 2 - 4 * N) →
    ¬ ((p : ℤ) ∣ T ^ 2 - 4 * N) → ¬ ((p : ℤ) ∣ N) → 1 ≤ k →
    ((k % 2 = 1 ∧ k + 3 ≤ p) → PDvd p 2 (S T N p k).1 ∧ PDvd p 2 (S T N p k).2) ∧
    ((k % 2 = 0 ∧ k + 2 ≤ p) → PDvd p 1 (S T N p k).1 ∧ PDvd p 1 (S T N p k).2)


/-- M1: the reflection (a,b) ↦ (p−a, p−b) permutes the interior box (it preserves p ∤ N(a+bω) because N(p(1+ω)−s) ≡ N(s) mod p). -/
theorem interior_reflect (T N : ℤ) (p : ℕ) (hp : 0 < p) :
    (interior T N p).image (fun x => (p - x.1, p - x.2)) = interior T N p := by
  sorry

/-- M2 (mod p): for every 1 ≤ k ≤ p−2 both coordinates of S_k are divisible by p. Proof idea: S_k ≡ Σ over all s ∈ (O/p)^× of s^{-k}
minus the two axes; the full-group sum vanishes unless the group exponent divides k (inert: p²−1; split: p−1) and each axis sum
Σ_b b^{-k} vanishes unless (p−1) | k. -/
theorem S_mod_p (T N : ℤ) (p k : ℕ) (hp : p.Prime) (h5 : 5 < p) (hD : ¬ IsSquare (T ^ 2 - 4 * N))
    (hD' : ¬ ((p : ℤ) ∣ T ^ 2 - 4 * N)) (hN : ¬ ((p : ℤ) ∣ N)) (hk : 1 ≤ k) (hkp : k + 2 ≤ p) :
    PDvd p 1 (S T N p k).1 ∧ PDvd p 1 (S T N p k).2 := by
  sorry

/-- M3 (reflection identity; SIGN CORRECTED 2026-12-13 per Auditor). The reflection (a,b) -> (p-a, p-b) sends s to e - s with e = p(1+w), and for ODD k,
(e - s)^{-k} = - s^{-k} (1 - e/s)^{-k}, hence  2 S_k = - sum_{j>=1} C(k+j-1, j) e^j S_{k+j}.
Mod p^2 the j = 1 term is the only one that survives, so  2 S_k + k p (1+w) S_{k+1} = 0 mod p^2, i.e. S_k = -(k/2) p (1+w) S_{k+1} mod p^3-type precision.
This is a pure reflection identity: it needs NO hypothesis on the order and no range on k, and it does not use S_{k+1} = 0 mod p. It DOES need p prime: with only 0 < p it is FALSE (composite p = 4, k = 1, T = -1, N = 0 gives 164/9, valuation 1; found by codex round 1, R1Composite.lean). Fixed 2026-12-13 06:36 PT: 0 < p -> p.Prime.
Numerics: research/signfix_check.out. -/
theorem S_odd_reflect (T N : ℤ) (p k : ℕ) (hp : p.Prime) (hk : k % 2 = 1) :
    PDvd p 2 ((mul T N (2, 0) (S T N p k)).1 + (mul T N (k * p, k * p) (S T N p (k + 1))).1) ∧
    PDvd p 2 ((mul T N (2, 0) (S T N p k)).2 + (mul T N (k * p, k * p) (S T N p (k + 1))).2) := by
  sorry

/-- M4: assembly. Given M2 for k+1, M3 gives p·(multiple of p) = p² for odd k. -/
theorem odd_from_milestones : Conj := by
  sorry

end QuadWolstPowersum

