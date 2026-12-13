import Mathlib
/-! Wolstenholme-type congruences for ALL POWER SUMS over EVERY quadratic order (Kalinin / Jiang–Sun setting).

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

/- Local arithmetic adapted from calderon-quad66/attempts/codex. -/
/-- Q(w) as a commutative ring: Mathlib's QuadraticAlgebra with w^2 = -N + T w. -/
abbrev K (T N : ℤ) := QuadraticAlgebra ℚ (-(N : ℚ)) (T : ℚ)
def toK (T N : ℤ) (u : ℚ × ℚ) : K T N := ⟨u.1, u.2⟩
def zK (T N : ℤ) (z : ℤ × ℤ) : K T N := ⟨(z.1 : ℚ), (z.2 : ℚ)⟩
def nrm (T N : ℤ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + T * z.1 * z.2 + N * z.2 ^ 2
def PI (p m : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) ^ m * a / b      -- q ∈ p^m Z_(p)
def PIK (p m : ℕ) {T N : ℤ} (x : K T N) : Prop := PI p m x.re ∧ PI p m x.im                -- x ∈ p^m Z_(p)[w]
theorem qwps_cast_ne_zero {p : ℕ} {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro h0
  apply hb
  have : b = 0 := by exact_mod_cast h0
  rw [this]
  exact dvd_zero _

theorem qwps_PI_zero {p : ℕ} (hp : p.Prime) (m : ℕ) : PI p m 0 :=
  ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem qwps_PI_add {p : ℕ} (hp : p.Prime) {m : ℕ} {a b : ℚ} (ha : PI p m a) (hb : PI p m b) :
    PI p m (a + b) := by
  obtain ⟨a1, b1, h1, rfl⟩ := ha
  obtain ⟨a2, b2, h2, rfl⟩ := hb
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, fun h => (hpp.dvd_or_dvd h).elim h1 h2, ?_⟩
  have := qwps_cast_ne_zero h1
  have := qwps_cast_ne_zero h2
  push_cast
  field_simp

/-- Cancel an integer factor prime to `p`. -/
theorem qwps_PI_cancel {p : ℕ} (hp : p.Prime) {m : ℕ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {s : ℚ}
    (h : PI p m ((c : ℚ) * s)) : PI p m s := by
  obtain ⟨a, b, hb, e⟩ := h
  have hpp := Nat.prime_iff_prime_int.mp hp
  refine ⟨a, b * c, fun h => (hpp.dvd_or_dvd h).elim hb hc, ?_⟩
  have hc0 := qwps_cast_ne_zero hc
  have hb0 := qwps_cast_ne_zero hb
  push_cast
  rw [eq_div_iff (mul_ne_zero hb0 hc0)]
  rw [eq_div_iff hb0] at e
  linear_combination e

/-- Bridge: `PI p m q` implies `PDvd p m q`. -/
theorem qwps_PI_PDvd {p : ℕ} (hp : p.Prime) {m : ℕ} {q : ℚ} (h : PI p m q) : PDvd p m q := by
  obtain ⟨a, b, hb, rfl⟩ := h
  have : Fact p.Prime := Fact.mk hp
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    have hb0 : (b : ℚ) ≠ 0 := qwps_cast_ne_zero hb
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) ha0) hb0,
      padicValRat.mul (pow_ne_zero _ hp0) ha0, padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    have : (0 : ℤ) ≤ (padicValInt p a : ℤ) := Int.natCast_nonneg _
    push_cast
    linarith

section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}

/- Arithmetic of the local ring in coordinates. -/
theorem qwps_PI_int (hp : p.Prime) (a : ℤ) : PI p 0 (a : ℚ) :=
  ⟨a, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp⟩

theorem qwps_PI_mul (hp : p.Prime) {a b : ℚ} (ha : PI p m a) (hb : PI p n b) :
    PI p (m + n) (a * b) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  obtain ⟨r,s,hs,rfl⟩ := hb
  refine ⟨u*r,v*s,fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hv hs,?_⟩
  push_cast
  rw [div_mul_div_comm, pow_add]
  ring

theorem qwps_PI_neg {a : ℚ} (ha : PI p m a) : PI p m (-a) := by
  obtain ⟨u,v,hv,rfl⟩ := ha
  exact ⟨-u,v,hv,by simp [neg_div]⟩

theorem qwps_PIK_add (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x+y) :=
  ⟨qwps_PI_add hp hx.1 hy.1, qwps_PI_add hp hx.2 hy.2⟩

theorem qwps_PIK_neg (hx : PIK p m x) : PIK p m (-x) :=
  ⟨qwps_PI_neg hx.1, qwps_PI_neg hx.2⟩

theorem qwps_PIK_sub (hp : p.Prime) (hx : PIK p m x) (hy : PIK p m y) :
    PIK p m (x-y) := by
  rw [sub_eq_add_neg]
  exact qwps_PIK_add hp hx (qwps_PIK_neg hy)

theorem qwps_PIK_mul (hp : p.Prime) (hx : PIK p m x) (hy : PIK p n y) :
    PIK p (m+n) (x*y) := by
  have H (a : ℚ) (ha : PI p 0 a) : PI p m (a * x.im) := by
    simpa only [zero_add] using qwps_PI_mul hp ha hx.2
  exact ⟨qwps_PI_add hp (qwps_PI_mul hp hx.1 hy.1)
    (qwps_PI_mul hp (H _ (qwps_PI_neg (qwps_PI_int hp N))) hy.2),
    qwps_PI_add hp (qwps_PI_add hp (qwps_PI_mul hp hx.1 hy.2)
      (qwps_PI_mul hp hx.2 hy.1)) (qwps_PI_mul hp (H _ (qwps_PI_int hp T)) hy.2)⟩

end

def invK (T N : ℤ) (z : ℤ × ℤ) : K T N :=
  ⟨((z.1 + T * z.2 : ℤ) : ℚ) / (nrm T N z : ℚ), ((-z.2 : ℤ) : ℚ) / (nrm T N z : ℚ)⟩

theorem qwps_invK_mul (T N : ℤ) (z : ℤ × ℤ) (h : nrm T N z ≠ 0) :
    zK T N z * invK T N z = 1 := by
  have hn : (nrm T N z : ℚ) ≠ 0 := by exact_mod_cast h
  apply QuadraticAlgebra.ext <;>
    simp only [zK,invK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
    field_simp <;> simp only [nrm] <;> push_cast <;> ring

theorem qwps_invK_mem (T N : ℤ) (p : ℕ) (_hp : p.Prime) (z : ℤ × ℤ)
    (h : ¬ (p : ℤ) ∣ nrm T N z) : PIK p 0 (invK T N z) :=
  ⟨⟨z.1 + T * z.2,_,h,by simp [invK]⟩,⟨-z.2,_,h,by simp [invK]⟩⟩

section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}
theorem qwps_PIK_half (hp : p.Prime) (h3 : 3 < p) (hx : PIK p m (2*x)) : PIK p m x := by
  have hc : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  rw [two_mul] at hx
  constructor
  · apply qwps_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.1
  · apply qwps_PI_cancel hp hc
    rw [Int.cast_ofNat,two_mul]; exact hx.2

theorem qwps_toK_mul (T N : ℤ) (u v : ℚ × ℚ) :
    toK T N (mul T N u v) = toK T N u * toK T N v := by
  apply QuadraticAlgebra.ext <;> simp [mul,toK] <;> ring

theorem qwps_PIK_zero (hp : p.Prime) (m : ℕ) : PIK p m (0 : K T N) :=
  ⟨qwps_PI_zero hp m, qwps_PI_zero hp m⟩

theorem qwps_PIK_nat (hp : p.Prime) (k : ℕ) : PIK p 0 (k : K T N) := by
  have h : (k : K T N) = toK T N (k,0) := by
    apply QuadraticAlgebra.ext <;> simp [toK]
  rw [h]
  exact ⟨show PI p 0 (k : ℚ) by simpa using qwps_PI_int hp (k : ℤ), qwps_PI_zero hp 0⟩

theorem qwps_PIK_pow (hp : p.Prime) (hx : PIK p 0 x) (k : ℕ) : PIK p 0 (x^k) := by
  induction k with
  | zero => simpa using (qwps_PIK_nat (T := T) (N := N) hp 1)
  | succ k ih => rw [pow_succ]; exact qwps_PIK_mul hp ih hx

theorem qwps_PIK_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → K T N)
    (h : ∀ i ∈ s, PIK p m (f i)) : PIK p m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (PIK p m) (fun _ _ => qwps_PIK_add hp) (qwps_PIK_zero hp m) h

/-- y = 1/(s-e), x = 1/s. The error at k+1 is y times the old error
plus (k+1)e² x^(k+2)y. -/
theorem qwps_taylor (hp : p.Prime) {e : K T N} (hx : PIK p 0 x)
    (hy : PIK p 0 y) (he : PIK p 1 e) (hd : y-x = e*x*y) (k : ℕ) :
    PIK p 2 (y^k - x^k - (k : K T N)*e*x^(k+1)) := by
  induction k with
  | zero => simpa using (qwps_PIK_zero (T := T) (N := N) hp 2)
  | succ k ih =>
    have h : y^(k+1) - x^(k+1) - ((k+1 : ℕ) : K T N)*e*x^(k+1+1) =
        (y^k - x^k - (k : K T N)*e*x^(k+1))*y +
        e*e*((k+1 : ℕ) : K T N)*x^(k+2)*y := by
      push_cast
      linear_combination (x^k + ((k : K T N)+1)*e*x^(k+1)) * hd
    rw [h]
    exact qwps_PIK_add hp (qwps_PIK_mul hp ih hy)
      (qwps_PIK_mul hp (qwps_PIK_mul hp (qwps_PIK_mul hp
        (qwps_PIK_mul hp he he) (qwps_PIK_nat hp (k+1))) (qwps_PIK_pow hp hx (k+2))) hy)

def flipBox (p : ℕ) (z : ℕ × ℕ) := (p-z.1,p-z.2)
def liftBox (z : ℕ × ℕ) : ℤ × ℤ := (z.1,z.2)

theorem qwps_bounds {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    (1 ≤ z.1 ∧ z.1 ≤ p - 1) ∧ (1 ≤ z.2 ∧ z.2 ≤ p - 1) ∧
    ¬ (p : ℤ) ∣ nrm T N (liftBox z) := by
  simpa only [interior, mem_filter, mem_product, mem_Icc, and_assoc, nrm, liftBox] using hz

theorem qwps_flip_mem {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    flipBox p z ∈ interior T N p := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hn⟩ := qwps_bounds hz
  simp only [interior, mem_filter, mem_product, mem_Icc, flipBox]
  refine ⟨by omega, fun ⟨d,hd⟩ => hn ?_⟩
  rw [Nat.cast_sub (by omega : z.1 ≤ p), Nat.cast_sub (by omega : z.2 ≤ p)] at hd
  refine ⟨d - ((p:ℤ) - 2*z.1 + T*(p-z.1-z.2 : ℤ) + N*(p-2*z.2 : ℤ)), ?_⟩
  simp only [nrm, liftBox]
  linear_combination hd

theorem qwps_flip_flip {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    flipBox p (flipBox p z) = z := by
  have := qwps_bounds hz
  unfold flipBox
  apply Prod.ext <;> simp only <;> omega

theorem qwps_interior_reflect (T N : ℤ) (p : ℕ) (hp : 0 < p) :
    (interior T N p).image (fun x => (p - x.1, p - x.2)) = interior T N p := by
  have _ := hp
  ext z
  rw [mem_image]
  exact ⟨fun ⟨x,hx,h⟩ => h ▸ qwps_flip_mem hx,
    fun hz => ⟨flipBox p z, qwps_flip_mem hz, qwps_flip_flip hz⟩⟩

def boxInv (T N : ℤ) (z : ℕ × ℕ) := invK T N (liftBox z)
def stepK (T N : ℤ) (p : ℕ) := toK T N (p,p)

theorem qwps_step (hp : p.Prime) : PIK p 1 (stepK T N p) := by
  have h : PI p 1 (p : ℚ) :=
    ⟨1,1,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp⟩
  exact ⟨h,h⟩

theorem qwps_step_cast (T N : ℤ) (p k : ℕ) :
    toK T N (k*p,k*p) = (k : K T N) * stepK T N p := by
  apply QuadraticAlgebra.ext <;> simp [toK,stepK]

theorem qwps_box_unit {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    zK T N (liftBox z) * boxInv T N z = 1 := by
  apply qwps_invK_mul
  exact fun h => (qwps_bounds hz).2.2 (h ▸ dvd_zero _)

theorem qwps_diff {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    -boxInv T N (flipBox p z) - boxInv T N z =
    stepK T N p * boxInv T N z * (-boxInv T N (flipBox p z)) := by
  have he : stepK T N p = zK T N (liftBox z) + zK T N (liftBox (flipBox p z)) := by
    have := qwps_bounds hz
    apply QuadraticAlgebra.ext <;>
      simp [stepK,toK,zK,liftBox,flipBox,Nat.cast_sub (by omega : z.1 ≤ p),
        Nat.cast_sub (by omega : z.2 ≤ p)]
  rw [he]
  linear_combination boxInv T N (flipBox p z) * qwps_box_unit hz +
    boxInv T N z * qwps_box_unit (qwps_flip_mem hz)

theorem qwps_local (hp : p.Prime) {k : ℕ} (hk : k % 2 = 1)
    {z : ℕ × ℕ} (hz : z ∈ interior T N p) :
    PIK p 2 (boxInv T N (flipBox p z)^k + boxInv T N z^k +
      (k : K T N) * stepK T N p * boxInv T N z^(k+1)) := by
  have h := qwps_taylor hp (qwps_invK_mem T N p hp _ (qwps_bounds hz).2.2)
    (qwps_PIK_neg (qwps_invK_mem T N p hp _ (qwps_bounds (qwps_flip_mem hz)).2.2))
    (qwps_step hp) (qwps_diff hz) k
  rw [(Nat.odd_iff.mpr hk).neg_pow] at h
  simpa only [boxInv, sub_eq_add_neg, neg_add, neg_neg] using qwps_PIK_neg h

def asAdd (T N : ℤ) : ℚ × ℚ →+ K T N where
  toFun := toK T N
  map_zero' := rfl
  map_add' _ _ := rfl

theorem qwps_invPow (T N : ℤ) (z : ℕ × ℕ) (k : ℕ) :
    toK T N (invPow T N (z.1,z.2) k) = boxInv T N z ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    unfold invPow
    rw [Function.iterate_succ_apply', qwps_toK_mul]
    congr 1
    apply QuadraticAlgebra.ext <;> simp [boxInv,invK,liftBox,nrm,inv,toK]

theorem qwps_sumK (T N : ℤ) (p k : ℕ) :
    toK T N (S T N p k) = ∑ z ∈ interior T N p, boxInv T N z ^ k := by
  change asAdd T N (S T N p k) = _
  rw [S, map_sum]
  exact sum_congr rfl fun z _ => qwps_invPow T N z k

theorem qwps_reflected_sum (T N : ℤ) (p k : ℕ) (hp : 0 < p) :
    ∑ z ∈ interior T N p, boxInv T N (flipBox p z) ^ k = toK T N (S T N p k) := by
  rw [qwps_sumK]
  have hi : Set.InjOn (flipBox p) (interior T N p : Set (ℕ × ℕ)) := by
    intro z hz w hw h
    exact (qwps_flip_flip hz).symm.trans ((congrArg (flipBox p) h).trans (qwps_flip_flip hw))
  exact (sum_image (f := fun z => boxInv T N z ^ k) hi).symm.trans
    (congrArg (fun s => ∑ z ∈ s, boxInv T N z ^ k) (qwps_interior_reflect T N p hp))

theorem qwps_reflectK (T N : ℤ) (p k : ℕ) (hp : p.Prime) (hk : k % 2 = 1) :
    PIK p 2 (2 * toK T N (S T N p k) +
      (k : K T N) * stepK T N p * toK T N (S T N p (k+1))) := by
  have h := qwps_PIK_sum hp (interior T N p) _ (fun _ hz => qwps_local hp hk hz)
  rw [sum_add_distrib, sum_add_distrib, qwps_reflected_sum T N p k hp.pos,
    ← qwps_sumK, ← mul_sum, ← qwps_sumK, ← two_mul] at h
  exact h

theorem qwps_two (T N : ℤ) : toK T N (2,0) = 2 := by
  apply QuadraticAlgebra.ext <;> simp [toK]

/-- M3 requires primality. See R1Composite.lean for the failure at p = 4. -/
theorem qwps_S_odd_reflect (T N : ℤ) (p k : ℕ) (hp : p.Prime) (hk : k % 2 = 1) :
    PDvd p 2 ((mul T N (2, 0) (S T N p k)).1 + (mul T N (k * p, k * p) (S T N p (k + 1))).1) ∧
    PDvd p 2 ((mul T N (2, 0) (S T N p k)).2 + (mul T N (k * p, k * p) (S T N p (k + 1))).2) := by
  have h := qwps_reflectK T N p k hp hk
  rw [← qwps_two T N, ← qwps_step_cast, ← qwps_toK_mul, ← qwps_toK_mul] at h
  exact ⟨qwps_PI_PDvd hp h.1, qwps_PI_PDvd hp h.2⟩

end
theorem qwps_PDvd_PI {p m : ℕ} (hp : p.Prime) {x : ℚ} (h : PDvd p m x) : PI p m x := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h with rfl|h
  · exact qwps_PI_zero hp m
  rw [padicValRat_def] at h
  have hd : ¬ (p:ℤ) ∣ (x.den:ℤ) := by
    intro e
    have ep : p ∣ x.den := by exact_mod_cast e
    have hv := one_le_padicValNat_of_dvd x.den_ne_zero ep
    have he : (p:ℤ)^1 ∣ x.num := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
    rw [pow_one] at he
    have hn : p ∣ x.num.natAbs := by
      rw [← Int.ofNat_dvd_left]; exact he
    have he' := Nat.dvd_gcd hn ep
    rw [x.reduced.gcd_eq_one] at he'
    exact hp.not_dvd_one he'
  obtain ⟨a,ha⟩ : (p:ℤ)^m ∣ x.num := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  refine ⟨a,x.den,hd,?_⟩
  have e := Rat.num_div_den x
  rw [ha] at e
  push_cast at e ⊢
  exact e.symm


theorem qwps_odd_step (T N : ℤ) (p k : ℕ) (hp : p.Prime) (h5 : 5 < p)
    (hk : k % 2 = 1)
    (hs : PDvd p 1 (S T N p (k+1)).1 ∧ PDvd p 1 (S T N p (k+1)).2) :
    PDvd p 2 (S T N p k).1 ∧ PDvd p 2 (S T N p k).2 := by
  have hr := qwps_S_odd_reflect T N p k hp hk
  have hh : PIK p 2 (toK T N (mul T N (2, 0) (S T N p k)) +
      toK T N (mul T N (k*p,k*p) (S T N p (k+1)))) :=
    ⟨qwps_PDvd_PI hp hr.1, qwps_PDvd_PI hp hr.2⟩
  rw [qwps_toK_mul, qwps_toK_mul, qwps_step_cast, qwps_two] at hh
  have hs' : PIK p 1 (toK T N (S T N p (k+1))) :=
    ⟨qwps_PDvd_PI hp hs.1, qwps_PDvd_PI hp hs.2⟩
  have hc := qwps_PIK_mul hp (qwps_PIK_mul hp (qwps_PIK_nat hp k) (qwps_step hp)) hs'
  have ht := qwps_PIK_sub hp hh hc
  rw [add_sub_cancel_right] at ht
  have h := qwps_PIK_half hp (by omega) ht
  exact ⟨qwps_PI_PDvd hp h.1, qwps_PI_PDvd hp h.2⟩

/-- Conditional assembly with precisely the M2 premise. -/
theorem qwps_assemble (modp : ∀ (T N : ℤ) (p k : ℕ), p.Prime → 5 < p →
    ¬ IsSquare (T ^ 2 - 4 * N) → ¬ ((p : ℤ) ∣ T ^ 2 - 4 * N) → ¬ ((p : ℤ) ∣ N) →
    1 ≤ k → k + 2 ≤ p → PDvd p 1 (S T N p k).1 ∧ PDvd p 1 (S T N p k).2) :
    Conj := by
  intro T N p k hp h5 hD hD' hN hk
  constructor
  · intro ho
    exact qwps_odd_step T N p k hp h5 ho.1
      (modp T N p (k+1) hp h5 hD hD' hN (by omega) ho.2)
  · intro he
    exact modp T N p k hp h5 hD hD' hN hk he.2


/- Scalar permutation argument copied and adapted from attempts/claude/R1ModP.lean. -/
section
variable {T N : ℤ} {p m n : ℕ} {x y : K T N}
theorem qwps_PIK_mul0 (hp : p.Prime) (hx : PIK p 0 x) (hy : PIK p n y) : PIK p n (x*y) := by
  simpa only [zero_add] using qwps_PIK_mul hp hx hy

theorem qwps_zK_mem (hp : p.Prime) (z : ℤ × ℤ) : PIK p 0 (zK T N z) :=
  ⟨qwps_PI_int hp _, qwps_PI_int hp _⟩

/-- Congruent elements of Z_(p)[w] have congruent powers (mod p^m). -/
theorem qwps_PIK_pow_sub (hp : p.Prime) (hx : PIK p 0 x) (hy : PIK p 0 y) (hxy : PIK p m (x - y))
    (k : ℕ) : PIK p 0 (x ^ k) ∧ PIK p m (x ^ k - y ^ k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero]; exact ⟨show PI p 0 (1 : ℚ) from by simpa using qwps_PI_int hp 1, qwps_PI_zero hp 0⟩
    · simpa using (qwps_PIK_zero hp m : PIK p m (0 : K T N))
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact qwps_PIK_mul hp ih.1 hx
    · have e : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + y * (x ^ k - y ^ k) := by ring
      rw [e]
      exact qwps_PIK_add hp (qwps_PIK_mul0 hp ih.1 hxy) (qwps_PIK_mul0 hp hy ih.2)

end

def scl (g p : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := ((g * x.1) % p, (g * x.2) % p)

theorem qwps_norm_scale (T N g p x y x' y' : ℤ) (hx : x' ≡ g * x [ZMOD p]) (hy : y' ≡ g * y [ZMOD p]) :
    x' ^ 2 + T * x' * y' + N * y' ^ 2 ≡ g ^ 2 * (x ^ 2 + T * x * y + N * y ^ 2) [ZMOD p] := by
  have h : x' ^ 2 + T * x' * y' + N * y' ^ 2 ≡
      (g * x) ^ 2 + T * (g * x) * (g * y) + N * (g * y) ^ 2 [ZMOD p] :=
    ((hx.pow 2).add (((Int.ModEq.refl T).mul hx).mul hy)).add ((Int.ModEq.refl N).mul (hy.pow 2))
  have e : (g * x) ^ 2 + T * (g * x) * (g * y) + N * (g * y) ^ 2 =
      g ^ 2 * (x ^ 2 + T * x * y + N * y ^ 2) := by ring
  rw [e] at h
  exact h

theorem qwps_mod_cong (g p a : ℕ) : (((g * a) % p : ℕ) : ℤ) ≡ (g : ℤ) * a [ZMOD p] := by
  have : (((g * a) % p : ℕ) : ℤ) = ((g : ℤ) * a) % p := by push_cast; rfl
  rw [this]
  exact Int.mod_modEq _ _

theorem qwps_scl_coord {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) {a : ℕ}
    (ha : a ∈ Icc 1 (p - 1)) : (g * a) % p ∈ Icc 1 (p - 1) := by
  rw [mem_Icc] at ha ⊢
  have hpa : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have h0 : (g * a) % p ≠ 0 := fun h =>
    ((Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h)).elim hg hpa
  have := Nat.mod_lt (g * a) hp.pos
  omega

theorem qwps_scl_mem (T N : ℤ) {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) (x : ℕ × ℕ)
    (hx : x ∈ interior T N p) : scl g p x ∈ interior T N p := by
  simp only [interior, mem_filter, mem_product] at hx ⊢
  obtain ⟨⟨h1, h2⟩, hn⟩ := hx
  refine ⟨⟨qwps_scl_coord hp hg h1, qwps_scl_coord hp hg h2⟩, ?_⟩
  intro hd
  have hc := qwps_norm_scale T N g p x.1 x.2 _ _ (qwps_mod_cong g p x.1) (qwps_mod_cong g p x.2)
  have hd2 : (p : ℤ) ∣ (g : ℤ) ^ 2 * ((x.1 : ℤ) ^ 2 + T * x.1 * x.2 + N * (x.2 : ℤ) ^ 2) :=
    (Int.ModEq.dvd_iff hc).mp hd
  have hpp := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd hd2 with h | h
  · exact hg (Int.natCast_dvd_natCast.mp (hpp.dvd_of_dvd_pow h))
  · exact hn h

theorem qwps_scl_coord_inj {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) {a b : ℕ}
    (ha : a ∈ Icc 1 (p - 1)) (hb : b ∈ Icc 1 (p - 1)) (h : (g * a) % p = (g * b) % p) : a = b := by
  rw [mem_Icc] at ha hb
  have hcop : Nat.gcd p g = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hg
  have h2 : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop h
  have h3 : a % p = b % p := h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact h3

theorem qwps_scl_injOn (T N : ℤ) {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) :
    Set.InjOn (scl g p) (interior T N p : Set (ℕ × ℕ)) := by
  intro x hx y hy h
  have hx' := mem_coe.mp hx
  have hy' := mem_coe.mp hy
  simp only [interior, mem_filter, mem_product] at hx' hy'
  simp only [scl, Prod.mk.injEq] at h
  exact Prod.ext (qwps_scl_coord_inj hp hg hx'.1.1 hy'.1.1 h.1)
    (qwps_scl_coord_inj hp hg hx'.1.2 hy'.1.2 h.2)

theorem qwps_sum_perm {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α) (σ : α → α)
    (hmap : ∀ z ∈ S, σ z ∈ S) (hinj : Set.InjOn σ S) (f : α → M) :
    ∑ z ∈ S, f (σ z) = ∑ z ∈ S, f z := by
  have himg : S.image σ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact hmap z hz
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

/-! ## The per-term congruence s^{-k} ≡ g^k (g s)^{-k} mod p -/

theorem qwps_term_cong (T N : ℤ) {p : ℕ} (hp : p.Prime) (g : ℤ) (z z' : ℤ × ℤ)
    (hz : ¬ (p : ℤ) ∣ nrm T N z) (hz' : ¬ (p : ℤ) ∣ nrm T N z')
    (h1 : z'.1 ≡ g * z.1 [ZMOD p]) (h2 : z'.2 ≡ g * z.2 [ZMOD p]) (k : ℕ) :
    PIK p 1 (invK T N z ^ k - zK T N (g, 0) ^ k * invK T N z' ^ k) := by
  have hn : nrm T N z ≠ 0 := fun h => hz (by rw [h]; exact dvd_zero _)
  have hn' : nrm T N z' ≠ 0 := fun h => hz' (by rw [h]; exact dvd_zero _)
  obtain ⟨d1, hd1⟩ := h1.symm.dvd
  obtain ⟨d2, hd2⟩ := h2.symm.dvd
  have hdiff : zK T N z' - zK T N (g, 0) * zK T N z = zK T N ((p : ℤ), 0) * zK T N (d1, d2) := by
    apply QuadraticAlgebra.ext
    · simp only [zK, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]
      have : ((z'.1 - g * z.1 : ℤ) : ℚ) = ((p * d1 : ℤ) : ℚ) := by rw [hd1]
      push_cast at this ⊢
      linarith
    · simp only [zK, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
      have : ((z'.2 - g * z.2 : ℤ) : ℚ) = ((p * d2 : ℤ) : ℚ) := by rw [hd2]
      push_cast at this ⊢
      linarith
  have hpK : PIK p 1 (zK T N ((p : ℤ), 0)) :=
    ⟨⟨1, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp [zK]⟩,
     by simpa [zK] using qwps_PI_zero hp 1⟩
  have e : invK T N z - zK T N (g, 0) * invK T N z' =
      invK T N z * invK T N z' * (zK T N z' - zK T N (g, 0) * zK T N z) := by
    have a1 := qwps_invK_mul T N z hn
    have a2 := qwps_invK_mul T N z' hn'
    linear_combination (zK T N (g, 0) * invK T N z') * a1 - (invK T N z) * a2
  have hx := qwps_invK_mem T N p hp z hz
  have hx' := qwps_invK_mem T N p hp z' hz'
  have hy : PIK p 0 (zK T N (g, 0) * invK T N z') := qwps_PIK_mul hp (qwps_zK_mem hp _) hx'
  have hxy : PIK p 1 (invK T N z - zK T N (g, 0) * invK T N z') := by
    rw [e, hdiff]
    exact qwps_PIK_mul0 hp (qwps_PIK_mul hp hx hx')
      (qwps_PIK_mul hp hpK (qwps_zK_mem hp _))
  have := (qwps_PIK_pow_sub hp hx hy hxy k).2
  rwa [mul_pow] at this

/-! ## A scalar g with g^k ≢ 1 mod p -/

theorem qwps_exists_g {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k + 2 ≤ p) :
    ∃ g : ℕ, ¬ p ∣ g ∧ ¬ (p : ℤ) ∣ 1 - (g : ℤ) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(u : ZMod p).val, ?_, ?_⟩
  · intro h
    have : ((u : ZMod p).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at this
    exact u.ne_zero this
  · intro h
    have h' : ((1 - (((u : ZMod p).val : ℕ) : ℤ) ^ k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h'
    rw [ZMod.natCast_zmod_val] at h'
    have h1 : u ^ k = 1 := by
      apply Units.ext
      push_cast
      exact (sub_eq_zero.mp h').symm
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    omega

/-! ## M2 -/

theorem qwps_zK_pow (T N g : ℤ) (k : ℕ) : zK T N (g, 0) ^ k = zK T N (g ^ k, 0) := by
  induction k with
  | zero => apply QuadraticAlgebra.ext <;> simp [zK]
  | succ k ih =>
    rw [pow_succ, ih]
    apply QuadraticAlgebra.ext <;> simp [zK, pow_succ]

theorem qwps_scalar_re (T N c : ℤ) (x : K T N) :
    (x - zK T N (c, 0) * x).re = ((1 - c : ℤ) : ℚ) * x.re := by
  simp only [zK, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]
  push_cast
  ring

theorem qwps_scalar_im (T N c : ℤ) (x : K T N) :
    (x - zK T N (c, 0) * x).im = ((1 - c : ℤ) : ℚ) * x.im := by
  simp only [zK, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
  push_cast
  ring

/-- Core: (1 - g^k) S_k ∈ p Z_(p)[w] for any natural g prime to p. -/
theorem qwps_S_scale (T N : ℤ) {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) (k : ℕ) :
    PIK p 1 (toK T N (S T N p k) - zK T N ((g : ℤ), 0) ^ k * toK T N (S T N p k)) := by
  have hmem : ∀ x ∈ interior T N p, ¬ (p : ℤ) ∣ nrm T N ((x.1 : ℤ), (x.2 : ℤ)) := by
    intro x hx
    simp only [interior, mem_filter] at hx
    exact hx.2
  have hperm := qwps_sum_perm (interior T N p) (scl g p) (qwps_scl_mem T N hp hg)
    (qwps_scl_injOn T N hp hg) (fun x => (invK T N ((x.1 : ℤ), (x.2 : ℤ))) ^ k)
  rw [qwps_sumK]
  unfold boxInv liftBox
  nth_rewrite 2 [← hperm]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply qwps_PIK_sum hp
  intro x hx
  exact qwps_term_cong T N hp g _ _ (hmem x hx) (hmem _ (qwps_scl_mem T N hp hg x hx))
    (qwps_mod_cong g p x.1) (qwps_mod_cong g p x.2) k

/-- M2 (exact statement of Milestones.lean `S_mod_p`). The hypotheses `h5`, `hD`, `hD'`, `hN` are not used. -/
theorem qwps_S_mod_p (T N : ℤ) (p k : ℕ) (hp : p.Prime) (h5 : 5 < p) (hD : ¬ IsSquare (T ^ 2 - 4 * N))
    (hD' : ¬ ((p : ℤ) ∣ T ^ 2 - 4 * N)) (hN : ¬ ((p : ℤ) ∣ N)) (hk : 1 ≤ k) (hkp : k + 2 ≤ p) :
    PDvd p 1 (S T N p k).1 ∧ PDvd p 1 (S T N p k).2 := by
  have _ := h5
  have _ := hD
  have _ := hD'
  have _ := hN
  obtain ⟨g, hg, hgk⟩ := qwps_exists_g hp hk hkp
  have h := qwps_S_scale T N hp hg k
  rw [qwps_zK_pow] at h
  obtain ⟨h1, h2⟩ := h
  rw [qwps_scalar_re] at h1
  rw [qwps_scalar_im] at h2
  change PI p 1 (((1 - (g : ℤ) ^ k : ℤ) : ℚ) * (S T N p k).1) at h1
  change PI p 1 (((1 - (g : ℤ) ^ k : ℤ) : ℚ) * (S T N p k).2) at h2
  exact ⟨qwps_PI_PDvd hp (qwps_PI_cancel hp hgk h1), qwps_PI_PDvd hp (qwps_PI_cancel hp hgk h2)⟩


theorem qwps_odd_from_milestones : Conj := qwps_assemble qwps_S_mod_p

theorem full_result : Conj := qwps_odd_from_milestones

end QuadWolstPowersum
