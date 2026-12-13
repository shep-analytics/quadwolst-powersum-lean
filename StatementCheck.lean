import Mathlib
import Proof

/-! Statement check. Everything from the namespace PanelRef on is the verbatim problem statement plus a theorem
    deriving it from the proof in Proof.lean. It typechecks only if the proved theorem is definitionally the statement. -/

/-! REFERENCE STATEMENT (appended by the checking pipeline). Verbatim copy of Statement.lean (definitions and Conj). -/
open Finset

namespace PanelRef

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
end PanelRef

theorem panel_full_check : PanelRef.Conj := by unfold PanelRef.Conj; exact @QuadWolstPowersum.full_result

#print axioms QuadWolstPowersum.full_result
#print axioms panel_full_check
