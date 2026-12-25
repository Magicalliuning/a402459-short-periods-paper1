import Mathlib

/- R2.H2 excerpt by YizhiJiao (Apache-2.0). Standalone adaptation. -/
namespace OMA.R_oeis_a402459_R2
/-- Exclude the exceptional prime factor simultaneously in the geometric sum
and the two values of the shorter block. -/
def H2 : Prop :=
  ∀ (w : List ℕ) (p : ℕ), w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    p.Prime → p % 3 = 1 → 3 ^ w.length ≡ 1 [MOD p] →
    (∃ z : ℕ, (∑ i ∈ Finset.range p, (3 ^ w.length) ^ i) = p * z ^ 2) →
    ¬ ∃ x y : ℕ, Nat.ofDigits 3 w = p * x ^ 2 ∧
      Nat.ofDigits 3 (w.map (· + 1)) = p * y ^ 2

end OMA.R_oeis_a402459_R2


/- The geometric-sum obstruction for repeated ternary words.
   Uses the repeated-block reduction by YizhiJiao. -/

open Finset

private def repSum (x n : ℕ) : ℕ := ∑ i ∈ range n, x ^ i

private theorem rep_add (x m n : ℕ) :
    repSum x (m + n) = repSum x m + x ^ m * repSum x n := by
  simp [repSum, sum_range_add, pow_add, mul_sum]

private theorem rep_geom (x n : ℕ) (hx : 1 ≤ x) :
    repSum x n * (x - 1) + 1 = x ^ n := by
  simpa only [repSum, Nat.sub_add_cancel hx] using geom_sum_mul_add (x - 1) n

private theorem rep_mod (x n m : ℕ) :
    repSum x m ≡ repSum x (m % n) [MOD repSum x n] := by
  have h (q : ℕ) : repSum x n ∣ repSum x (n * q) := by
    induction q with
    | zero => simp [repSum]
    | succ q ih =>
      rw [Nat.mul_succ, rep_add]
      exact dvd_add ih (dvd_mul_left _ _)
  conv_lhs => rw [← Nat.mod_add_div m n, rep_add]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (h (m / n)) _)

private theorem rep_one {x n : ℕ} (hx : x ≡ 1 [MOD n]) (k : ℕ) :
    repSum x k ≡ k [MOD n] := by
  simpa [repSum] using Nat.ModEq.sum (s := range k) (fun i _ => hx.pow i)

private theorem rep_four {x n : ℕ} (hx : x % 4 = 3) (hn : Odd n) :
    repSum x n % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp [repSum]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, rep_add]
    have h2 : repSum x 2 % 4 = 0 := by
      rw [repSum, geom_sum_two]
      omega
    rw [Nat.add_mod, Nat.mul_mod, h2, ih]
    simp

private theorem jac_rep_x (x : ℕ) {n : ℕ} (hn : 0 < n) :
    Int.gcd (x : ℤ) (repSum x n) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Int.gcd_natCast_natCast, repSum, geom_sum_succ, Nat.gcd_mul_left_add_right,
    Nat.gcd_one_right]

/-- If r is even, the factor -x^r has Jacobi symbol one modulo the odd sum. -/
private theorem rep_complement {x n r : ℕ} (h4 : repSum x n % 4 = 1)
    (hr : r < n) (heven : Even r) :
    jacobiSym (repSum x r) (repSum x n) = jacobiSym (repSum x (n - r)) (repSum x n) := by
  have hodd : Odd (repSum x n) := Nat.odd_iff.mpr (by omega)
  have hneg : (repSum x r : ℤ) ≡ (-1 : ℤ) * (x : ℤ) ^ r * repSum x (n - r)
      [ZMOD repSum x n] := by
    have he : repSum x r + x ^ r * repSum x (n - r) = repSum x n := by
      rw [← rep_add, Nat.add_sub_of_le hr.le]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    rw [Int.mul_assoc, ← Int.natCast_pow, ← Int.natCast_mul]
    omega
  have hpow : jacobiSym x (repSum x n) ^ r = 1 := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, pow_mul, jacobiSym.sq_one (jac_rep_x x (by omega : 0 < n)), one_pow]
  rw [jacobiSym.mod_left' hneg.eq]
  simp only [jacobiSym.mul_left, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four h4,
    jacobiSym.pow_left, hpow, one_mul]

/-- Only the denominator index must be odd. After reducing m modulo n,
use r if odd and n - r otherwise, so reciprocity always has sign +1. -/
private theorem rep_jac {x : ℕ} (hx4 : x % 4 = 3)
    (n : ℕ) (hn : Odd n) (m : ℕ) (hc : m.Coprime n) :
    jacobiSym (repSum x m) (repSum x n) = 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have hn2 := Nat.odd_iff.mp hn
    have hn0 : 0 < n := by omega
    by_cases hn1 : n = 1
    · subst n
      simp [repSum]
    let r := m % n
    have hr : r < n := Nat.mod_lt _ hn0
    have hrn : r.Coprime n := by
      change Nat.gcd (m % n) n = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
    have hr0 : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, Nat.coprime_zero_left] at hrn
      contradiction
    have h4 := rep_four hx4 hn
    have hodd : Odd (repSum x n) := Nat.odd_iff.mpr (by omega)
    have sub (t : ℕ) (ht : t < n) (ho : Odd t) (htc : t.Coprime n) :
        jacobiSym (repSum x t) (repSum x n) = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (rep_four hx4 ho) hodd]
      exact ih t ht ho n htc.symm
    have hmod : (repSum x m : ℤ) ≡ repSum x r [ZMOD repSum x n] :=
      Int.natCast_modEq_iff.mpr (rep_mod x n m)
    rw [jacobiSym.mod_left' hmod.eq]
    by_cases ho : Odd r
    · exact sub _ hr ho hrn
    rw [rep_complement h4 hr (Nat.not_odd_iff_even.mp ho)]
    have ht : Odd (n - r) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    exact sub (n - r) (by omega) ht ((Nat.coprime_self_sub_left hr.le).mpr hrn)

/-- Reduce the geometric sum modulo p and test it against a nonsquare. -/
private theorem odd_obstruction {x p z : ℕ} (hx : 1 < x) (hx4 : x % 4 = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : repSum x p = p * z ^ 2) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx1 : x ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hg := congrArg (fun t : ℕ => (t : ZMod p)) (rep_geom x p hx.le)
    rw [he] at hg
    simpa [ZMod.natCast_self, ZMod.pow_card] using hg.symm
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp2)
  have po := hp.odd_of_ne_two hp2
  let m := a.val
  have hma : (m : ZMod p) = a := ZMod.natCast_zmod_val a
  have hcop : m.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have ha0 := hma.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    exact ha ⟨0, by simp [ha0]⟩
  have hns : jacobiSym (repSum x m) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (rep_one hx1 m), hma]
    exact ha
  have h := rep_jac hx4 p po m hcop
  have hz : z ≠ 0 := by
    intro h0
    have hpos := rep_four hx4 po
    simp [he, h0] at hpos
  rw [he, jacobiSym.mul_right' _ hp.ne_zero (pow_ne_zero 2 hz), hns,
    jacobiSym.pow_right] at h
  have hnonneg := Int.sq_nonneg (jacobiSym (repSum x m) z)
  omega

/- A pair (x,y) denotes x√T + y√(T-1). We work entirely with integer
   coordinates. The step multiplies by (√T + √(T-1))². -/
private def pellStep (T : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2*T - 1)*z.1 + 2*(T-1)*z.2, 2*T*z.1 + (2*T - 1)*z.2)

private def pellCube (T : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * (T*z.1^2 + 3*(T-1)*z.2^2), z.2 * (3*T*z.1^2 + (T-1)*z.2^2))

private def pellOK (T : ℤ) (z : ℤ × ℤ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ T*z.1^2 - (T-1)*z.2^2 = 1

private theorem pell_step_ok {T : ℤ} (hT : 2 ≤ T) {z : ℤ × ℤ} (hz : pellOK T z) :
    pellOK T (pellStep T z) := by
  obtain ⟨hx, hy, he⟩ := hz
  have h₁ : 0 < 2*T - 1 := by omega
  have h₂ : 0 < 2*(T-1) := by omega
  have h₃ : 0 < 2*T := by omega
  refine ⟨Int.add_pos (Int.mul_pos h₁ hx) (Int.mul_pos h₂ hy),
    Int.add_pos (Int.mul_pos h₃ hx) (Int.mul_pos h₁ hy), ?_⟩
  refine Eq.trans ?_ he
  dsimp [pellStep]
  grind only

/- Writing d = y - x, the preceding pair is (a,d-a) with
   a*x = 1 + (T-1)*d². This identity gives both strict positivity bounds. -/
private theorem pell_descent {T x y : ℤ} (hT : 2 ≤ T) (h : pellOK T (x,y)) (hx : 1 < x) :
    ∃ a b : ℤ, a < x ∧ pellOK T (a,b) ∧ pellStep T (a,b) = (x,y) := by
  obtain ⟨_, hy, he⟩ := h
  change 0 < y at hy
  change T*x^2 - (T-1)*y^2 = 1 at he
  have hxy : x < y := by
    apply Int.lt_of_not_ge
    intro hle
    have hsq : y^2 ≤ x^2 := by
      have h := Int.mul_self_le_mul_self (show 0 ≤ y by omega) hle
      simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h
    have h₁ := Int.mul_nonneg (show 0 ≤ T-1 by omega) (Int.sub_nonneg_of_le hsq)
    have h₂ := Int.mul_self_le_mul_self (show 0 ≤ (2 : ℤ) by omega) (show 2 ≤ x by omega)
    grind only
  let d := y - x
  let a := x - 2*(T-1)*d
  have hd : 0 < d := Int.sub_pos_of_lt hxy
  have hd₁ : 0 < (T-1)*d := Int.mul_pos (by omega) hd
  have hd₂ : 0 < (T-1)*d^2 := Int.mul_pos (by omega) (Int.pow_pos hd)
  have hax : a*x = 1 + (T-1)*d^2 := by
    dsimp [a, d]
    grind only
  have ha : 0 < a := Int.pos_of_mul_pos_left (by omega) (by omega : 0 < x)
  have had : a < d := by
    have hlt : 2*(T-1)*d < x := Int.lt_of_sub_pos ha
    have hge : 1 ≤ (T-1)*d^2 := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hlt hd
    apply Int.lt_of_mul_lt_mul_right (a := x) _ (by omega)
    grind only
  refine ⟨a, d-a, ?_, ⟨ha, Int.sub_pos_of_lt had, ?_⟩, ?_⟩
  · dsimp [a]
    grind only
  · refine Eq.trans ?_ he
    dsimp [a, d]
    grind only
  · apply Prod.ext <;> dsimp [pellStep, a, d] <;> grind only

/- The three consecutive positions are just before, at, and just after a
   cube. Advancing past the last one advances the cube root by one step. -/
private def pellGroup (T : ℤ) (z : ℤ × ℤ) : Prop :=
  ∃ q, pellOK T q ∧ (pellStep T z = pellCube T q ∨
    z = pellCube T q ∨ z = pellStep T (pellCube T q))

private theorem pell_cube_step (T : ℤ) (q : ℤ × ℤ) :
    pellStep T (pellStep T (pellStep T (pellCube T q))) = pellCube T (pellStep T q) := by
  apply Prod.ext <;> dsimp [pellStep, pellCube] <;> grind only

private theorem pell_group_step {T : ℤ} (hT : 2 ≤ T) {z : ℤ × ℤ} (h : pellGroup T z) :
    pellGroup T (pellStep T z) := by
  obtain ⟨q, hq, h | h | h⟩ := h
  · exact ⟨q, hq, Or.inr (Or.inl h)⟩
  · exact ⟨q, hq, Or.inr (Or.inr (congrArg (pellStep T) h))⟩
  · exact ⟨pellStep T q, pell_step_ok hT hq, Or.inl (by rw [h, pell_cube_step])⟩

private theorem pell_group {T x y : ℤ} (hT : 2 ≤ T) (h : pellOK T (x,y)) :
    pellGroup T (x,y) := by
  induction hn : x.toNat using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    by_cases hx : 1 < x
    · obtain ⟨a, b, hlt, hab, hstep⟩ := pell_descent hT h hx
      have : pellGroup T (a,b) := ih a.toNat (by omega) hab rfl
      rw [← hstep]
      exact pell_group_step hT this
    · have hx₀ : 0 < x := h.1
      have hx₁ : x = 1 := by omega
      subst x
      have hy : 0 < y := h.2.1
      have he : T*1^2 - (T-1)*y^2 = 1 := h.2.2
      have hy₁ : y = 1 := by
        have hsq : y^2 = 1 := by
          apply Int.eq_of_mul_eq_mul_left (show T - 1 ≠ 0 by omega)
          grind only
        have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ y by omega)
        grind only
      subst y
      refine ⟨(1,1), h, Or.inl ?_⟩
      apply Prod.ext <;> dsimp [pellStep, pellCube] <;> grind only

private theorem pell_back_step (T : ℤ) (z : ℤ × ℤ) :
    (2*T-1)*(pellStep T z).1 - 2*(T-1)*(pellStep T z).2 = z.1 := by
  dsimp [pellStep]
  grind only

/- Modulo three the first coordinate of a cube vanishes. A solution with
   first coordinate divisible by three cannot be adjacent to such a cube,
   since its second coordinate is a unit modulo three. -/
private theorem pell_is_cube {T x y : ℤ} (hT : (3 : ℤ) ∣ T) (hx : (3 : ℤ) ∣ x)
    (he : T*x^2 - (T-1)*y^2 = 1) (hg : pellGroup T (x,y)) :
    ∃ q, pellOK T q ∧ (x,y) = pellCube T q := by
  obtain ⟨q, hq, h⟩ := hg
  have hc : (3 : ℤ) ∣ (pellCube T q).1 :=
    Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hT)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_refl 3))))
  have ha : (3 : ℤ) ∣ (2*T-1)*x := Int.dvd_mul_of_dvd_right hx
  have hb : ¬ (3 : ℤ) ∣ 2*(T-1)*y := by
    rw [Int.mul_assoc, Int.sub_mul, Int.one_mul]
    have hTy : (3 : ℤ) ∣ T*y := Int.dvd_mul_of_dvd_left hT
    intro hd
    have hy : (3 : ℤ) ∣ y := by omega
    have hy₂ : (3 : ℤ) ∣ y^2 := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right hy
    have hbad : (3 : ℤ) ∣ T*x^2 - (T-1)*y^2 :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_left hT) (Int.dvd_mul_of_dvd_right hy₂)
    rw [he] at hbad
    omega
  rcases h with h | h | h
  · have hl : (2*T-1)*x + 2*(T-1)*y = (pellCube T q).1 := congrArg Prod.fst h
    omega
  · exact ⟨q, hq, h⟩
  · have hr := pell_back_step T (pellCube T q)
    rw [← h] at hr
    change (2*T-1)*x - 2*(T-1)*y = (pellCube T q).1 at hr
    omega

private theorem pell_factor {T x y : ℤ} (hT : 2 ≤ T) (ht : (3 : ℤ) ∣ T)
    (hx : (3 : ℤ) ∣ x) (h : pellOK T (x,y)) :
    ∃ a : ℤ, 0 < a ∧ x = a * (4*T*a^2 - 3) := by
  obtain ⟨q, hq, he⟩ := pell_is_cube ht hx h.2.2 (pell_group hT h)
  refine ⟨q.1, hq.1, (congrArg Prod.fst he).trans ?_⟩
  dsimp [pellCube]
  have heq := hq.2.2
  exact congrArg (q.1 * ·) (by grind only)

/- If 4·3^l - 3 is itself a power of three with l positive, it is at least
   nine. Divisibility by nine forces l = 1. -/
private theorem pell_power_gap {l j : ℕ} (hl : 0 < l)
    (he : 4 * 3^l - 3 = 3^j) : l = 1 := by
  have h₁ := Nat.le_self_pow hl.ne' 3
  have hj : 2 ≤ j := by
    by_contra hlt
    have hj₁ : 3^j ≤ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd : 9 ∣ 3^j := Nat.pow_dvd_pow 3 hj
  by_contra hne
  have hd' : 9 ∣ 3^l := Nat.pow_dvd_pow 3 (show 2 ≤ l by omega)
  omega

private theorem pell_power_unique {b n a : ℕ} (hb : 0 < b)
    (he : 3^n = a * (4 * 3^b * a^2 - 3)) : b = 1 ∧ n = 2 := by
  have ha : a ∣ 3^n := ⟨_, he⟩
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ha
  rw [Nat.mul_assoc 4, ← Nat.pow_mul, ← Nat.pow_add] at he
  have hd : 4 * 3^(b+k*2) - 3 ∣ 3^n := by
    rw [he]
    exact Nat.dvd_mul_left _ _
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hl := pell_power_gap (by omega : 0 < b+k*2) hj
  have hk : k = 0 := by omega
  refine ⟨by omega, Nat.pow_right_injective (by decide : 2 ≤ 3) ?_⟩
  change 3^n = 3^2
  rw [he, hl, hk]
  decide

private theorem pell_cast_factor {b n : ℕ} {a : ℤ} (hb : 0 < b) (ha : 0 < a)
    (he : ((3^n : ℕ) : ℤ) = a * (4 * ((3^b : ℕ) : ℤ) * a^2 - 3)) :
    3^n = a.toNat * (4 * 3^b * a.toNat^2 - 3) := by
  have hge : 3 ≤ 4 * 3^b * a.toNat^2 := by
    have ht := Nat.le_self_pow hb.ne' 3
    have ha₂ : 1 ≤ a.toNat^2 := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul (show 3 ≤ 4 * 3^b by omega) ha₂
    omega
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, Int.natCast_sub hge, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_pow a.toNat 2, Int.toNat_of_nonneg (show 0 ≤ a by omega)]
  exact he

private theorem pell_square_odd {b m y : ℕ} (hb : 0 < b) (hm : 0 < m)
    (he : repSum (3^b) (2*m+1) = y^2) : b = 1 ∧ m = 2 := by
  let T := 3^b
  have ht : 3 ≤ T := Nat.le_self_pow hb.ne' 3
  have ht₁ : 1 ≤ T := by omega
  have hx : 0 < T^m := Nat.pow_pos ht₁
  have hg : y^2 * (T-1) + 1 = T * (T^m)^2 := by
    change repSum T (2*m+1) = y^2 at he
    have hg := rep_geom T (2*m+1) ht₁
    rw [he, Nat.pow_succ T (2*m), Nat.mul_comm 2 m, Nat.pow_mul, Nat.mul_comm ((T^m)^2)] at hg
    exact hg
  have hy : 0 < y := by
    have hge := Nat.mul_le_mul ht (show 1 ≤ (T^m)^2 from Nat.pow_pos hx)
    by_contra! hzero
    rw [show y = 0 by omega, Nat.zero_pow (by decide : 0 < 2), Nat.zero_mul] at hg
    omega
  have hs : pellOK (T : ℤ) (((T^m : ℕ) : ℤ), (y : ℤ)) := by
    refine ⟨by change 0 < ((T^m : ℕ) : ℤ); omega, by change 0 < (y : ℤ); omega, ?_⟩
    have hz := congrArg (fun k : ℕ => (k : ℤ)) hg
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub ht₁, Int.natCast_one,
      Int.natCast_pow] at hz
    rw [Int.mul_comm ((y : ℤ)^2)] at hz
    change (T : ℤ) * ((T^m : ℕ) : ℤ)^2 - ((T : ℤ)-1) * (y : ℤ)^2 = 1
    rw [Int.natCast_pow T m]
    omega
  have ht₃ : (3 : ℕ) ∣ T := Nat.pow_dvd_pow 3 (show 1 ≤ b from hb)
  have hx₃ : (3 : ℕ) ∣ T^m := Nat.dvd_trans ht₃
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow T (show 1 ≤ m from hm))
  obtain ⟨a, ha, hfac⟩ := pell_factor (by omega : 2 ≤ (T : ℤ))
    (Int.natCast_dvd_natCast.mpr ht₃) (Int.natCast_dvd_natCast.mpr hx₃) hs
  unfold T at hfac
  rw [← Nat.pow_mul] at hfac
  obtain ⟨hb₁, hn⟩ := pell_power_unique hb (pell_cast_factor hb ha hfac)
  rw [hb₁, Nat.one_mul] at hn
  exact ⟨hb₁, hn⟩

private theorem pell_rep_square {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (ho : Odd p) :
    (∃ y : ℕ, repSum (3^b) p = y^2) ↔ b = 1 ∧ p = 5 := by
  constructor
  · rintro ⟨y, he⟩
    obtain ⟨m, rfl⟩ := ho
    have := hp.two_le
    obtain ⟨hb₁, hm⟩ := pell_square_odd hb (by omega : 0 < m) he
    exact ⟨hb₁, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have h := rep_geom 3 5 (by decide)
    change repSum 3 5 * 2 + 1 = 243 at h
    exact ⟨11, by change repSum 3 5 = 121; omega⟩

private theorem no_rep_square {b p y : ℕ} (hb : 0 < b) (hp : p.Prime) (hp3 : p % 3 = 1)
    (he : repSum (3^b) p = y^2) : False := by
  have ho := hp.odd_of_ne_two (by omega)
  have hp₅ := ((pell_rep_square hb hp ho).mp ⟨y, he⟩).2
  omega

/-- Clear the denominator of the complementary factor, staying in ℕ. -/
private theorem even_rep_cross {x : ℕ} (hx : 1 < x) (p : ℕ) :
    repSum (x ^ 2) p * (x + 1) = repSum x p * (x ^ p + 1) := by
  have diff (u : ℕ) : (u + 1) * (u - 1) = u ^ 2 - 1 := by
    simpa only [Nat.one_pow] using (Nat.pow_two_sub_pow_two u 1).symm
  have geom {u : ℕ} (hu : 1 ≤ u) : repSum u p * (u - 1) = u ^ p - 1 :=
    Nat.eq_sub_of_add_eq (rep_geom u p hu)
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt hx)
  calc
    _ = (x ^ 2) ^ p - 1 := by
      rw [Nat.mul_assoc, diff, geom (Nat.one_le_pow 2 x hx.le)]
    _ = (x ^ p + 1) * (x ^ p - 1) := by
      rw [diff, ← Nat.pow_mul, Nat.pow_mul']
    _ = _ := by
      rw [← geom hx.le, ← Nat.mul_assoc, Nat.mul_comm (x ^ p + 1)]

/-- For odd x and p, the quotient (x^p + 1)/(x + 1) is integral.
Any common divisor with the first factor divides 2, and the first factor is odd. -/
private theorem even_rep_factor {x p : ℕ} (hx : 1 < x) (ho : Odd x) (hp : Odd p) :
    ∃ q : ℕ, repSum (x ^ 2) p = repSum x p * q ∧ (repSum x p).Coprime q := by
  obtain ⟨q, hq⟩ : x + 1 ∣ x ^ p + 1 := by
    simpa only [Nat.one_pow] using hp.nat_add_dvd_pow_add_pow x 1
  refine ⟨q, ?_, ?_⟩
  · apply Nat.mul_right_cancel (Nat.succ_pos x)
    rw [even_rep_cross hx, hq, Nat.mul_comm (x + 1) q, Nat.mul_assoc]
  · have hs : Odd (repSum x p) := by
      have hpow (i : ℕ) : Odd (x ^ i) := ho.pow
      rw [repSum, Finset.odd_sum_iff_odd_card_odd]
      simpa only [hpow, Finset.filter_true, Finset.card_range] using hp
    have hc : (repSum x p).Coprime (x ^ p + 1) := by
      rw [← rep_geom x p hx.le, Nat.add_assoc, Nat.coprime_mul_left_add_right]
      exact hs.coprime_two_right
    rw [hq] at hc
    exact hc.coprime_mul_left_right

/-- In a coprime product equal to p times a square, cancel p on the side it divides. -/
private theorem even_square_split {a b p z : ℕ} (hc : a.Coprime b) (hp : p.Prime)
    (he : a * b = p * z ^ 2) :
    (∃ y : ℕ, a = y ^ 2) ∨ (∃ y : ℕ, a = p * y ^ 2) := by
  have extract {u v : ℕ} (huv : u.Coprime v) (h : u * v = z ^ 2) :
      ∃ y : ℕ, u = y ^ 2 := by
    refine ⟨z.gcd u, ?_⟩
    rw [Nat.pow_two] at h ⊢
    exact (Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul huv h.symm).symm
  have hd : p ∣ a * b := ⟨z ^ 2, he⟩
  rcases hp.dvd_mul.mp hd with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · rw [Nat.mul_assoc] at he
    obtain ⟨y, hy⟩ := extract hc.coprime_mul_left (Nat.mul_left_cancel hp.pos he)
    exact Or.inr ⟨y, by rw [hy]⟩
  · rw [Nat.mul_left_comm] at he
    exact Or.inl (extract hc.coprime_mul_left_right (Nat.mul_left_cancel hp.pos he))

private theorem even_three_pow_four {h : ℕ} (ho : h % 2 = 1) : 3 ^ h % 4 = 3 := by
  rw [show h = 2 * (h / 2) + 1 by omega, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod, show 3 ^ 2 % 4 = 1 by decide, Nat.one_pow]

/-- Descend one factor of 2 at a time. The two inputs are Sections 1 and 2. -/
private theorem even_h2
    (odd_obstruction : ∀ {x p z : ℕ}, 1 < x → x % 4 = 3 → p.Prime → p ≠ 2 →
      repSum x p = p * z ^ 2 → False)
    (no_rep_square : ∀ {b p y : ℕ}, 0 < b → p.Prime → p % 3 = 1 →
      repSum (3 ^ b) p = y ^ 2 → False) :
    OMA.R_oeis_a402459_R2.H2 := by
  intro w p hw _ hp hp3 _ hex _
  obtain ⟨z, hz⟩ := hex
  have hwpos : 0 < w.length := by
    apply List.length_pos_iff.mpr
    intro hnil
    rw [hnil, List.getLast?_nil] at hw
    contradiction
  have hp2 : p ≠ 2 := by omega
  have descent (h z : ℕ) (hh : 0 < h) (he : repSum (3 ^ h) p = p * z ^ 2) : False := by
    induction h using Nat.strongRecOn generalizing z with
    | ind h ih =>
      by_cases ho : h % 2 = 1
      · exact odd_obstruction (Nat.one_lt_pow hh.ne' (by decide : 1 < 3))
          (even_three_pow_four ho) hp hp2 he
      let b := h / 2
      have hb : 0 < b := by omega
      have hlt : b < h := by omega
      have hpow : Odd (3 ^ b) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
      obtain ⟨q, hq, hc⟩ :=
        even_rep_factor (Nat.one_lt_pow hb.ne' (by decide : 1 < 3)) hpow (hp.odd_of_ne_two hp2)
      have hprod : repSum (3 ^ b) p * q = p * z ^ 2 := by
        rw [← hq, ← Nat.pow_mul, show b * 2 = h by omega, he]
      rcases even_square_split hc hp hprod with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact no_rep_square hb hp hp3 hy
      · exact ih b hlt y hb hy
  exact descent w.length z hwpos hz

theorem OMA.solution : OMA.R_oeis_a402459_R2.H2 := by
  exact even_h2 @odd_obstruction @no_rep_square

#print axioms OMA.solution
