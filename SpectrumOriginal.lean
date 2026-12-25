import Mathlib

/- A402459 R2.H1 | SpectrumOriginal | partial results only.
Liuning Peng (Magicalliuning), assisted by OpenAI Codex.
R2 by YizhiJiao, reduced roots by ruben-deev. Apache-2.0.
Standalone adaptation. R2 excerpts below retain the upstream definitions and proof. -/
namespace OMA.R_oeis_a402459_R2

/-- Exclude canonical words that are not a repetition of a shorter block. -/
def H1 : Prop :=
  ∀ w : List ℕ, w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    (∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten) →
    IsSquare (Nat.ofDigits 3 w) →
    ¬ IsSquare (Nat.ofDigits 3 (w.map (· + 1)))

/-- Concatenating copies is multiplication by a geometric sum. -/
theorem repeated_value (w : List ℕ) (p : ℕ) :
    Nat.ofDigits 3 (List.replicate p w).flatten =
      (∑ i ∈ Finset.range p, (3 ^ w.length) ^ i) * Nat.ofDigits 3 w := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, ih, geom_sum_succ]
    ring

end OMA.R_oeis_a402459_R2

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

namespace OMA.R_oeis_a402459_R2_H1_R1

private theorem remainder {q t b s : ℕ} (hs : s < q) (he : t = 2*q*b+s) :
    t % q = s := by
  rw [he, show 2*q*b+s = s+q*(2*b) by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hs]

theorem read_avoids {q a n : ℕ} (hq : 0 < q) {w : List ℕ}
    (h : (w.length = n ∧ (∀ d ∈ w, d ≤ 1) ∧
      3^n * a = 2*q * Nat.ofDigits 3 w + (3^n * a) % q)) : (∀ j < n, 3 * ((3^j * a) % q) < q ∨ 2*q ≤ 3 * ((3^j * a) % q)) := by
  rcases h with ⟨rfl, hd, he⟩
  induction w with
  | nil => simp
  | cons d w ih =>
    have hd1 := hd d (by simp)
    have htail : ∀ c ∈ w, c ≤ 1 := fun c hc => hd c (List.mem_cons_of_mem d hc)
    let x := 3^w.length * a
    let s := (3^((d::w).length)*a)%q
    let b := Nat.ofDigits 3 w
    have hs : s < q := Nat.mod_lt _ hq
    have e : 3*x = 3*(2*q*b) + 2*q*d + s := by
      calc
        3*x = 3^((d::w).length)*a := by simp only [x, List.length_cons, pow_succ]; ring
        _ = _ := by rw [he, Nat.ofDigits_cons]; unfold b s; ring
    have hl : 2*q*b ≤ x := by omega
    have hu : x - 2*q*b < q := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp only [mul_zero, mul_one] at e <;> omega
    have hr : x % q = x - 2*q*b := remainder (b := b) hu (by omega)
    have ht : x = 2*q*b + x%q := by omega
    intro j hj
    by_cases h : j < w.length
    · exact ih htail ht j h
    · have ej : j = w.length := by simp only [List.length_cons] at hj; omega
      subst j
      change 3*(x%q) < q ∨ 2*q ≤ 3*(x%q)
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp only [mul_zero, mul_one] at e <;> omega

theorem avoids_read {q a n : ℕ} (ha : a < q) (h : (∀ j < n, 3 * ((3^j * a) % q) < q ∨ 2*q ≤ 3 * ((3^j * a) % q))) :
    ∃ w : List ℕ, (w.length = n ∧ (∀ d ∈ w, d ≤ 1) ∧
      3^n * a = 2*q * Nat.ofDigits 3 w + (3^n * a) % q) := by
  induction n with
  | zero => exact ⟨[], by simp [Nat.mod_eq_of_lt ha]⟩
  | succ n ih =>
    obtain ⟨w, hw, hd, he⟩ := ih (fun j hj => h j (by omega))
    let t := (3^n*a)%q
    have ht : t < q := Nat.mod_lt _ (by omega)
    have hstep : ∃ d ≤ 1, ∃ s < q, 3*t = 2*q*d+s := by
      rcases h n (by omega) with h0 | h2
      · exact ⟨0, by decide, 3*t, h0, by simp⟩
      · change 2*q ≤ 3*t at h2
        exact ⟨1, by decide, 3*t-2*q, by omega, by omega⟩
    obtain ⟨d, hd1, s, hs, e⟩ := hstep
    have eqn : 3^(n+1)*a = 2*q*Nat.ofDigits 3 (d::w)+s := by
      rw [pow_succ', mul_assoc, he, Nat.ofDigits_cons]
      unfold t at e
      rw [mul_add, e]
      ring
    refine ⟨d::w, by simp [hw], ?_, ?_⟩
    · simpa using And.intro hd1 hd
    · rw [remainder hs eqn]
      exact eqn

theorem avoids_iff {q a n : ℕ} (ha : a < q) :
    (∀ j < n, 3 * ((3^j * a) % q) < q ∨ 2*q ≤ 3 * ((3^j * a) % q)) ↔ ∃ w : List ℕ, (w.length = n ∧ (∀ d ∈ w, d ≤ 1) ∧
      3^n * a = 2*q * Nat.ofDigits 3 w + (3^n * a) % q) :=
  ⟨avoids_read ha, fun ⟨_,h⟩ => read_avoids (by omega) h⟩

theorem read_unique {q a n : ℕ} (hq : 0 < q) {w v : List ℕ}
    (hw : (w.length = n ∧ (∀ d ∈ w, d ≤ 1) ∧
      3^n * a = 2*q * Nat.ofDigits 3 w + (3^n * a) % q)) (hv : (v.length = n ∧ (∀ d ∈ v, d ≤ 1) ∧
      3^n * a = 2*q * Nat.ofDigits 3 v + (3^n * a) % q)) : w = v := by
  refine Nat.ofDigits_inj_of_len_eq (b := 3) (by decide) (hw.1.trans hv.1.symm)
    (fun d hd => by have := hw.2.1 d hd; omega)
    (fun d hd => by have := hv.2.1 d hd; omega) ?_
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*q)
    (Nat.add_right_cancel (hw.2.2.symm.trans hv.2.2))

theorem period_dvd_iff (q n : ℕ) : (orderOf (3 : ZMod q)) ∣ n ↔ 3^n ≡ 1 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact orderOf_dvd_iff_pow_eq_one

theorem closed_return {q a : ℕ} {w : List ℕ} (ha : a < q) (hc : 3^w.length*a = 2*q*Nat.ofDigits 3 w + a) :
    (3^w.length*a)%q = a := remainder ha hc

theorem closed_period {q a : ℕ} {w : List ℕ} (ha : a < q) (hc : 3^w.length*a = 2*q*Nat.ofDigits 3 w + a)
    (hcop : Nat.Coprime a q) : (orderOf (3 : ZMod q)) ∣ w.length := by
  apply (period_dvd_iff q w.length).mpr
  apply Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one
  rw [one_mul]
  exact (closed_return ha hc).trans (Nat.mod_eq_of_lt ha).symm

theorem repeated_length (v : List ℕ) (p : ℕ) :
    (List.replicate p v).flatten.length = p*v.length := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem telescope (x n : ℕ) :
    x^n + (∑ j ∈ Finset.range n, x^j) = 1 + (∑ j ∈ Finset.range n, x^j)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, add_mul]
    omega

theorem repeated_closed_iff {q a p : ℕ} {v : List ℕ} (hp : 0 < p) :
    3^(List.replicate p v).flatten.length*a = 2*q*Nat.ofDigits 3 (List.replicate p v).flatten + a ↔ 3^v.length*a = 2*q*Nat.ofDigits 3 v + a := by
  let S := ∑ j ∈ Finset.range p, (3^v.length)^j
  have hs : 0 < S :=
    Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.mpr hp.ne')
  have et : (3^v.length)^p + S = 1 + S * 3^v.length := telescope _ _
  rw [repeated_length, OMA.R_oeis_a402459_R2.repeated_value, Nat.mul_comm p, pow_mul]
  change (3^v.length)^p*a = 2*q*(S * Nat.ofDigits 3 v) + a ↔ _
  rw [← Nat.add_right_cancel_iff (n := S*a), ← add_mul, et, add_mul, one_mul,
    show 2*q*(S * Nat.ofDigits 3 v) + a + S*a =
      a + S*(2*q*Nat.ofDigits 3 v + a) by ring, Nat.add_left_cancel_iff, mul_assoc]
  exact Nat.mul_right_inj hs.ne'

theorem primitive_of_period {q a : ℕ} {w : List ℕ} (ha : a < q)
    (hc : 3^w.length*a = 2*q*Nat.ofDigits 3 w + a) (hcop : Nat.Coprime a q) (hn : 0 < w.length)
    (hper : (orderOf (3 : ZMod q)) = w.length) : (∀ p v, Nat.Prime p → w ≠ (List.replicate p v).flatten) := by
  intro p v hp eq
  subst w
  have hd := closed_period ha ((repeated_closed_iff hp.pos).mp hc) hcop
  rw [hper, repeated_length] at hd
  rw [repeated_length] at hn
  have hv : 0 < v.length := Nat.pos_of_mul_pos_left hn
  have hle := Nat.le_of_dvd hv hd
  have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt hv
  omega

theorem period_of_primitive {q a : ℕ} {w : List ℕ} (ha : a < q)
    (hc : 3^w.length*a = 2*q*Nat.ofDigits 3 w + a) (hcop : Nat.Coprime a q)
    (hd : ∀ d ∈ w, d ≤ 1) (hp : (∀ p v, Nat.Prime p → w ≠ (List.replicate p v).flatten)) : (orderOf (3 : ZMod q)) = w.length := by
  have hread : (w.length = w.length ∧ (∀ d ∈ w, d ≤ 1) ∧
      3^w.length * a = 2*q * Nat.ofDigits 3 w + (3^w.length * a) % q) := ⟨rfl,hd,by rw [closed_return ha hc]; exact hc⟩
  have hav := read_avoids (by omega) hread
  obtain ⟨b,hb⟩ := closed_period ha hc hcop
  by_cases h : b = 1
  · simpa [h] using hb.symm
  obtain ⟨p,hp',c,hc'⟩ := Nat.exists_prime_and_dvd h
  let k := (orderOf (3 : ZMod q)) * c
  have hk : w.length = p*k := by rw [hb,hc']; unfold k; ring
  have hkb : k ≤ w.length := by
    rw [hk]
    simpa using Nat.mul_le_mul_right k hp'.one_lt.le
  have hret : (3^k*a)%q = a := by
    have hmod := ((period_dvd_iff q k).mp (dvd_mul_right _ _)).mul_right a
    rw [one_mul] at hmod
    exact Eq.trans hmod (Nat.mod_eq_of_lt ha)
  obtain ⟨v,hv,hdv,hev⟩ := avoids_read ha (n := k) (fun j hj => hav j (lt_of_lt_of_le hj hkb))
  have hvcl : 3^v.length*a = 2*q*Nat.ofDigits 3 v + a := by rw [hv]; rwa [hret] at hev
  have hrc := (repeated_closed_iff hp'.pos).mpr hvcl
  have hlen : (List.replicate p v).flatten.length = w.length := by rw [repeated_length,hv,← hk]
  apply (hp p v hp' (read_unique (by omega) hread ⟨hlen, ?_, ?_⟩)).elim
  · intro d hd'
    obtain ⟨l,hl,hmem⟩ := List.mem_flatten.mp hd'
    exact hdv d ((List.mem_replicate.mp hl).2 ▸ hmem)
  · rw [hlen] at hrc
    rw [closed_return ha hc]
    exact hrc

/-- Ternary digit increment without division or truncated subtraction. -/
theorem shift (w : List ℕ) : 2*Nat.ofDigits 3 (w.map (·+1))+1 =
    2*Nat.ofDigits 3 w + 3^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [List.map_cons, List.length_cons, Nat.ofDigits_cons, pow_succ]
    omega

theorem binary_bound (w : List ℕ) (hd : ∀ d ∈ w, d ≤ 1) :
    2*Nat.ofDigits 3 w + 1 ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have := hd d (by simp)
    specialize ih (fun c hc => hd c (List.mem_cons_of_mem d hc))
    rw [List.length_cons, pow_succ, Nat.ofDigits_cons]
    omega

theorem leading {w : List ℕ} (hl : w.getLast? = some 1) :
    3^w.length ≤ 3 * Nat.ofDigits 3 w := by
  obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  simp only [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append,
    List.length_cons, List.length_nil, pow_succ, mul_one]
  omega

theorem closed_leading {q a : ℕ} {w : List ℕ} (hbnd : a < q) (ha : 2*q ≤ 3*a)
    (hn : 0 < w.length) (hd : ∀ d ∈ w, d ≤ 1) (hc : 3^w.length*a = 2*q*Nat.ofDigits 3 w + a) :
    w.getLast? = some 1 := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos hn
  obtain ⟨v,hv⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hw)
  generalize w.getLast hw = b at hv
  subst w
  have hb := hd b (by simp)
  by_cases h : b = 1
  · subst b; simp
  have hz : b = 0 := by omega
  subst b
  have hbd := binary_bound v (fun d h => hd d (by simp [h]))
  simp only [List.length_append, List.length_cons, List.length_nil, pow_succ,
    Nat.ofDigits_append, Nat.ofDigits_singleton, mul_zero, add_zero] at hc
  have h1 := Nat.mul_le_mul_left (3^v.length) ha
  have h2 := Nat.mul_le_mul_left q hbd
  nlinarith [Nat.zero_le (q * 3^v.length)]

private theorem sq3 (x : ℕ) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h : x%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases x%3 <;> decide

theorem low_digits {x y L : ℕ} (hL : 0 < L)
    (he : 2*y^2+1 = 2*x^2+3^L) : 3 ∣ x ∧ ¬3 ∣ y := by
  have hpow : 3 ∣ 3^L := dvd_pow_self 3 hL.ne'
  have hx := sq3 x
  have hy := sq3 y
  have hx0 : x^2%3 = 0 := by omega
  refine ⟨Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hx0), ?_⟩
  intro h
  have hv : 3 ∣ y^2 := dvd_pow h (by decide)
  omega

theorem cop_den {u v q : ℕ} (h : Nat.Coprime u v) (he : v^2 = u^2+q) :
    Nat.Coprime (u^2) q := by
  have ht := (h.pow_left 2).pow_right 2
  rw [he,add_comm, Nat.coprime_add_self_right] at ht
  exact ht

theorem scaled_cycle {q a g : ℕ} {w : List ℕ}
    (hs : 3^w.length = 2*q*g^2+1) (hx : Nat.ofDigits 3 w = g^2*a) :
    3^w.length*a = 2*q*Nat.ofDigits 3 w + a := by rw [hs,hx]; ring

theorem normalize {w : List ℕ} (hl : w.getLast? = some 1)
    (hd : ∀ d ∈ w, d ≤ 1) (hp : (∀ p v, Nat.Prime p → w ≠ (List.replicate p v).flatten))
    {x y : ℕ} (hx : Nat.ofDigits 3 w = x^2)
    (hy : Nat.ofDigits 3 (w.map (·+1)) = y^2) :
    ∃ u v q g : ℕ, (0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
      2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
      ∀ j < (orderOf (3 : ZMod q)), 3*((3^j*u^2)%q) < q ∨ 2*q ≤ 3*((3^j*u^2)%q)) ∧ x = g*u ∧ y = g*v ∧ (orderOf (3 : ZMod q)) = w.length := by
  have hn : 0 < w.length := by
    obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp hl
    simp
  have he := shift w
  rw [hx,hy] at he
  have hlead := leading hl
  have hbd := binary_bound w hd
  rw [hx] at hlead hbd
  have hpow : 0 < 3^w.length := by positivity
  have xp : 0 < x := Nat.pos_of_ne_zero (by intro h; simp [h] at hlead)
  have hxy : x^2 < y^2 := by
    have := Nat.one_lt_pow hn.ne' (by decide : 1 < 3)
    omega
  let g := x.gcd y
  let u := x / g
  let v := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y xp
  have hu : x = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hv : y = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hxu : x^2 = g^2*u^2 := by rw [hu,mul_pow]
  have hyv : y^2 = g^2*v^2 := by rw [hv,mul_pow]
  have hgg : 0 < g^2 := by positivity
  have huv : u^2 < v^2 := (Nat.mul_lt_mul_left hgg).mp (by rwa [← hxu,← hyv])
  let q := v^2-u^2
  have heq : v^2 = u^2+q := by unfold q; omega
  have hs : 3^w.length = 2*q*g^2+1 := by
    rw [hxu,hyv,heq] at he
    nlinarith
  have hlo : 2*q < 3*u^2 := (Nat.mul_lt_mul_left hgg).mp (by
    rw [hxu,hs] at hlead; nlinarith)
  have hhi : u^2 < q := by
    rw [mul_assoc 2 q] at hs
    have hneq : x^2 ≠ q*g^2 := by
      intro h
      have hy2 : y^2 = 2*x^2 := by omega
      have ⟨h3x,h3y⟩ := low_digits hn he
      apply h3y
      apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
      rw [hy2]
      exact dvd_mul_of_dvd_right (dvd_pow h3x (by decide)) _
    apply (Nat.mul_lt_mul_left hgg).mp
    rw [← hxu, mul_comm (g^2) q]
    omega
  have hcl := scaled_cycle hs (hx.trans hxu)
  have hper := period_of_primitive hhi hcl (cop_den hc heq) hd hp
  refine ⟨u,v,q,g,⟨Nat.pos_of_mul_pos_left (hu ▸ xp), hc, heq, hg, hlo, hhi,
    hper.symm ▸ hs, ?_⟩,hu,hv,hper⟩
  rw [hper]
  exact read_avoids (by omega) ⟨rfl,hd,by rw [closed_return hhi hcl]; exact hcl⟩

theorem recover {u v q g : ℕ} (h : (0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
      2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
      ∀ j < (orderOf (3 : ZMod q)), 3*((3^j*u^2)%q) < q ∨ 2*q ≤ 3*((3^j*u^2)%q))) :
    ∃ w : List ℕ, w.getLast? = some 1 ∧ (∀ d ∈ w, d ≤ 1) ∧ (∀ p v, Nat.Prime p → w ≠ (List.replicate p v).flatten) ∧
    Nat.ofDigits 3 w = (g*u)^2 ∧ Nat.ofDigits 3 (w.map (·+1)) = (g*v)^2 ∧
    w.length = (orderOf (3 : ZMod q)) := by
  obtain ⟨w, hw, hd, he⟩ := avoids_read h.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h.2.2.2.2.2.1
  have hg := h.2.2.2.1
  have hscale := h.2.2.2.2.2.2.1
  have hL : 0 < (orderOf (3 : ZMod q)) := by
    by_contra! h0
    have hpos : 0 < 2*q*g^2 := by positivity
    rw [show (orderOf (3 : ZMod q)) = 0 by omega,pow_zero] at hscale
    omega
  have hs : 3^w.length = 2*q*g^2+1 := by rwa [hw]
  have hr : (3^(orderOf (3 : ZMod q))*u^2)%q = u^2 := by
    apply remainder (b := g^2*u^2) h.2.2.2.2.2.1
    rw [hscale]
    ring
  rw [hr] at he
  have hcl : 3^w.length*(u^2) = 2*q*Nat.ofDigits 3 w + (u^2) := by rwa [hw]
  have hn : 0 < w.length := by omega
  rw [hscale] at he
  have hx : Nat.ofDigits 3 w = g^2*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*q by omega)
    nlinarith
  refine ⟨w, closed_leading h.2.2.2.2.2.1 h.2.2.2.2.1.le hn hd hcl, hd,
    primitive_of_period h.2.2.2.2.2.1 hcl (cop_den h.2.1 h.2.2.1) hn hw.symm,
    by rw [hx,mul_pow], ?_, hw⟩
  have hxy := shift w
  rw [hs,hx] at hxy
  rw [mul_pow,h.2.2.1]
  nlinarith

theorem exact_reduction : OMA.R_oeis_a402459_R2.H1 ↔ ∀ u v q g : ℕ, ¬(0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
      2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
      ∀ j < (orderOf (3 : ZMod q)), 3*((3^j*u^2)%q) < q ∨ 2*q ≤ 3*((3^j*u^2)%q)) := by
  constructor
  · intro h u v q g hp
    obtain ⟨w,hl,hd,hw,hx,hy,_⟩ := recover hp
    exact h w hl hd hw ⟨g*u,by rw [hx,pow_two]⟩ ⟨g*v,by rw [hy,pow_two]⟩
  · intro h w hl hd hw hx hy
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨u,v,q,g,hp,_⟩ := normalize hl hd hw
      (x := x) (y := y) (by rwa [pow_two]) (by rwa [pow_two])
    exact h u v q g hp

/-- The arithmetic input forces a narrow interval for both factors and
    excludes the very small values of the smaller factor. -/
theorem pair_bounds {u v q g : ℕ} (h : (0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
      2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
      ∀ j < (orderOf (3 : ZMod q)), 3*((3^j*u^2)%q) < q ∨ 2*q ≤ 3*((3^j*u^2)%q))) :
    3 ∣ u ∧ 4 ≤ v-u ∧ 4*(v-u) < v+u ∧ v+u < 6*(v-u) ∧
    q = (v-u)*(v+u) := by
  have hp := h.1
  have he := h.2.2.1
  have hlo := h.2.2.2.2.1
  have hhi := h.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.1
  have hg := h.2.2.2.1
  have hq : 0 < q := by omega
  have hl : 0 < (orderOf (3 : ZMod q)) := by
    by_contra! h0
    rw [show (orderOf (3 : ZMod q)) = 0 by omega, pow_zero] at hs
    have : 0 < 2*q*g^2 := by positivity
    omega
  have hdiv := low_digits (x := g*u) (y := g*v) hl (by
    rw [mul_pow,mul_pow,he,hs]
    ring)
  have hu : 3 ∣ u := by
    rcases Nat.prime_three.dvd_mul.mp hdiv.1 with hd|hd
    · exact (hdiv.2 (dvd_mul_of_dvd_left hd _)).elim
    · exact hd
  have huv : u < v := by nlinarith
  have h1 : 3*v < 5*u := by
    by_contra! h0
    nlinarith [Nat.pow_le_pow_left h0 2]
  have h2 : 7*u < 5*v := by
    by_contra! h0
    nlinarith [Nat.pow_le_pow_left h0 2]
  have hd : ¬3 ∣ v-u := by
    intro h3
    have : 3 ∣ v := by omega
    exact hdiv.2 (dvd_mul_of_dvd_right this g)
  refine ⟨hu, by omega, by omega, by omega, ?_⟩
  have hv : v = (v-u)+u := by omega
  nlinarith [congrArg (fun t : ℕ => t^2) hv]
theorem period_pos {u v q g : ℕ} (h : (0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
      2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
      ∀ j < (orderOf (3 : ZMod q)), 3*((3^j*u^2)%q) < q ∨ 2*q ≤ 3*((3^j*u^2)%q))) : 0 < (orderOf (3 : ZMod q)) := by
  have hq := h.2.2.2.2.2.1
  have hg := h.2.2.2.1
  have hs := h.2.2.2.2.2.2.1
  by_contra! h0
  rw [show (orderOf (3 : ZMod q)) = 0 by omega,pow_zero] at hs
  have hpos : 0 < 2*q*g^2 := by
    have : 0 < q := by omega
    positivity
  omega
private theorem geom_expansion (a j : ℕ) :
    ∃ S z w : ℕ, (a+1)^j = a*S+1 ∧ S = j+a*z ∧
      2*S+a*j = 2*j+a*j^2+a^2*w := by
  induction j with
  | zero => exact ⟨0,0,0,by simp⟩
  | succ j ih =>
    obtain ⟨S,z,w,hs,hz,hw⟩ := ih
    refine ⟨S+(a+1)^j,z+S,w+2*z,?_,?_,?_⟩
    · rw [pow_succ,hs]; ring
    · rw [hs]; linarith only [hz]
    · rw [hs]
      nlinarith only [hw,congrArg (fun x : ℕ => a*x) hz]


private theorem end_digit_pair {w : List ℕ} (hd : ∀ d ∈ w, d ≤ 1) :
    let x := Nat.ofDigits 3 w
    x%9=0 ∨ x%9=1 ∨ x%9=3 ∨ x%9=4 := by
  cases w with
  | nil => decide
  | cons a w =>
    have ha := hd a (by simp)
    cases w with
    | nil => simp [Nat.ofDigits_cons]; omega
    | cons b u =>
      have hb := hd b (by simp)
      simp only [Nat.ofDigits_cons]
      omega

private theorem end_eq {a b m : ℕ} (h : a ≡ b [MOD m]) (hl : a < b+m) (hr : b < a+m) :
    a=b := by
  rcases lt_trichotomy a b with h1|h1|h1
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((Nat.modEq_iff_dvd' h1.le).mp h)
    omega
  · exact h1
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((Nat.modEq_iff_dvd' h1.le).mp h.symm)
    omega

private theorem end_shift {a b m : ℕ} (h : a ≡ b [MOD m]) :
    ∃ l r : ℕ, a+m*l=b+m*r := by
  refine ⟨b/m,a/m,?_⟩
  have := Nat.div_add_mod a m
  have := Nat.div_add_mod b m
  change a%m=b%m at h
  omega

private theorem end_digits_conflict {H a b V W r i : ℕ}
    (hh : H%9=0) (hi : i ≤ 3) (hw : W%9=0)
    (ha : a%9=0 ∨ a%9=1 ∨ a%9=3 ∨ a%9=4)
    (hb : b%9=0 ∨ b%9=1 ∨ b%9=3 ∨ b%9=4)
    (hv : V%9=0 ∨ V%9=1 ∨ V%9=3 ∨ V%9=4)
    (hr : r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=4)
    (h1 : 2*W+4*a+3=2*b+2*i+H)
    (h2 : 2*a+H+4*W=2*V+2*H+3)
    (h3 : (r+W)%9=(1+2*V)%9) : False := by
  have hv' : V%9=(a+3)%9 := by
    clear * - hh hw h2
    omega
  have ha' : a%9=0 ∨ a%9=1 := by
    clear * - ha hv hv'
    omega
  have h4 : a%9=1 := by
    clear * - ha' hv' hw h3 hr
    omega
  clear * - h4 hi hh hb hw h1
  omega

/-- The low two blocks and the next two digits are incompatible with
    the four integers allowed by the leading two blocks. -/
theorem end_carry_barrier {H X a b i W V r M : ℕ}
    (hH : 9 ≤ H) (hh : H%9=0) (ho : H%2=1) (hi : i ≤ 3)
    (ha0 : H ≤ 3*a) (ha1 : 2*a < H) (hb0 : 2*b < H)
    (hw0 : 2*W < H) (hv0 : 2*V < H) (hw : X%9=0)
    (ha : a%9=0 ∨ a%9=1 ∨ a%9=3 ∨ a%9=4)
    (hb : b%9=0 ∨ b%9=1 ∨ b%9=3 ∨ b%9=4)
    (hv : V%9=0 ∨ V%9=1 ∨ V%9=3 ∨ V%9=4)
    (hr : r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=4)
    (hx : X=W+H*(V+H*r))
    (htop : M+2*a+2=H*a+b+i)
    (hlow : M+(H-1)^2/2 ≡ (H-1)^2*X [MOD 9*H^2]) : False := by
  let R := (H-1)/2
  have hR : 2*R+1=H := by unfold R; omega
  let B := a+R-1
  have hB : B+1=a+R := by unfold B; omega
  let C := M+(H-1)^2/2
  have hc : C+2*a+1=H*B+(b+i+R) := by
    have hs : (H-1)^2/2+H=H*R+R+1 := by
      rw [show H-1=2*R by omega,show (2*R)^2=2*(2*R^2) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),← hR]
      ring
    unfold C
    nlinarith only [htop,hs,congrArg (fun t => H*t) hB]
  have hh1 : 9 ∣ H := Nat.dvd_of_mod_eq_zero hh
  have hww : W%9=0 := by
    have := dvd_mul_of_dvd_left hh1 (V+H*r)
    omega
  have hwc : C ≡ W [MOD H] := by
    have hmod : C ≡ (H-1)^2*X [MOD H] :=
      hlow.of_dvd (dvd_mul_of_dvd_right (dvd_pow_self H (by decide : 2 ≠ 0)) _)
    have h1 : (H-1)^2 ≡ 1 [MOD H] := by
      have h0 : (H-1)^2=1+H*(H-2) := by
        have h2 : H=H-2+2 := by omega
        generalize H-2=z at h2 ⊢
        rw [h2,show z+2-1=z+1 by omega]; ring
      rw [h0]; exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have h2 : X ≡ W [MOD H] := by
      rw [hx]; exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    exact hmod.trans (by simpa only [one_mul] using h1.mul h2)
  have hJ : W+2*a+1=b+i+R := by
    apply end_eq (m := H) _ (by omega) (by omega)
    refine ((hwc.symm.add_right (2*a)).add_right 1).trans ?_
    rw [hc,add_comm]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have hC : C=H*B+W := by omega
  obtain ⟨l,t,he⟩ := end_shift hlow
  change C+9*H^2*l=(H-1)^2*X+9*H^2*t at he
  have he' : B+2*X+H*(9*l)=V+H*(r+X+9*t) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < H)
    have h1 : (H-1)^2*X+2*H*X=X+H^2*X := by
      have h0 : H=H-1+1 := by omega
      generalize H-1=z at h0 ⊢
      rw [h0]; ring
    nlinarith only [he,hC,h1,hx]
  have hcarry : B+2*W=V+H := by
    apply end_eq (m := H) _ (by omega) (by omega)
    have h1 : B+2*X ≡ V [MOD H] := by
      have h2 : B+2*X ≡ V+H*(r+X+9*t) [MOD H] := by
        rw [← he']; exact Nat.ModEq.symm (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
      exact h2.trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
    have h2 : W ≡ X [MOD H] := by
      rw [hx]; exact Nat.ModEq.symm (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
    exact (((h2.mul_left 2).add_left B).trans h1).trans
      (Nat.ModEq.symm (Nat.add_modEq_left_iff.mpr (dvd_refl _)))
  have htail : 1+2*V+2*(H*r)+9*l=r+X+9*t := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < H)
    nlinarith only [he',hcarry,hx]
  have := dvd_mul_of_dvd_left hh1 r
  have ht9 : (r+W)%9=(1+2*V)%9 := by
    clear * - htail hw hww this
    omega
  exact end_digits_conflict hh hi hww ha hb hv hr (by omega) (by omega) ht9

private theorem end_top {H Q X M a b r t : ℕ} (hH : 9 ≤ H) (hh : H%9=0)
    (hx0 : 2*Q < 3*X) (hx : X < Q) (hr : r < Q) (ht : t < Q)
    (he : H*X=2*Q*a+r) (hf : H*r=2*Q*b+t)
    (lo : (H-1)^2*X ≤ 2*Q*M+4*Q) (hi : 2*Q*M ≤ (H-1)^2*X+2*Q) :
    H ≤ 3*a ∧ ∃ i : ℕ, i ≤ 3 ∧ M+2*a+2=H*a+b+i := by
  have h3 : H ≤ 3*a := by
    have h1 := Nat.mul_lt_mul_of_pos_left hx0 (by omega : 0 < H)
    by_contra! hl
    have h2 := Nat.mul_le_mul_left (2*Q) (show 3*a+3 ≤ H by omega)
    nlinarith only [h1,h2,he,hr,Nat.zero_le Q]
  have hid : (H-1)^2*X+2*r+2*Q*(2*a)=2*Q*(H*a+b)+t+X := by
    have hu : (H-1)^2*X+2*H*X=X+H^2*X := by
      have h0 : H=H-1+1 := by omega
      generalize H-1=z at h0 ⊢
      rw [h0]; ring
    nlinarith only [hu,he,hf,congrArg (fun z => H*z) he]
  have hlow : H*a+b ≤ M+2*a+2 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (2*Q) (show M+2*a+2+1 ≤ H*a+b by omega)
    rw [mul_add,mul_add,mul_add,mul_one,mul_two] at h'
    omega
  have hhigh : M+2*a+2 ≤ H*a+b+3 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (2*Q) (show H*a+b+2 ≤ M+2*a by omega)
    rw [mul_add, mul_add (2*Q) M, mul_two] at h'
    omega
  exact ⟨h3,M+2*a+2-(H*a+b),by omega,by omega⟩

private theorem end_split {X m L : ℕ} {w : List ℕ}
    (hd : ∀ d ∈ w, d ≤ 1) (hs : w.length=L) (hx : X=Nat.ofDigits 3 w)
    (hm : 2*m ≤ L) :
    ∃ W V r : ℕ, X=W+3^m*(V+3^m*r) ∧ 2*W < 3^m ∧ 2*V < 3^m ∧
      (V%9=0 ∨ V%9=1 ∨ V%9=3 ∨ V%9=4) ∧ (r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=4) := by
  let u := w.drop m
  have he : ∀ d ∈ u, d ≤ 1 := fun d h => hd d (List.mem_of_mem_drop h)
  have hl : u.length=L-m := by simp [u,hs]
  have h1 : (w.take m).length=m := by rw [List.length_take,hs,min_eq_left (by omega)]
  have h2 : (u.take m).length=m := by rw [List.length_take,hl,min_eq_left (by omega)]
  have hw' : ∀ d ∈ w.take m, d ≤ 1 := fun d h => hd d (List.mem_of_mem_take h)
  have hu' : ∀ d ∈ u.take m, d ≤ 1 := fun d h => he d (List.mem_of_mem_take h)
  refine ⟨Nat.ofDigits 3 (w.take m),Nat.ofDigits 3 (u.take m),Nat.ofDigits 3 (u.drop m),
    ?_,?_,?_,end_digit_pair hu',end_digit_pair (fun d h => he d (List.mem_of_mem_drop h))⟩
  · have hw := congrArg (Nat.ofDigits 3) (List.take_append_drop m w)
    have hu := congrArg (Nat.ofDigits 3) (List.take_append_drop m u)
    rw [Nat.ofDigits_append,h1] at hw
    rw [Nat.ofDigits_append,h2] at hu
    rw [hx,← hw]
    exact congrArg (fun z => Nat.ofDigits 3 (w.take m)+3^m*z) hu.symm
  · have := binary_bound (w.take m) hw'
    rwa [h1] at this
  · have := binary_bound (u.take m) hu'
    rwa [h2] at this

/-- A separation inequality for an initial pair of blocks and a terminal
    pair plus two digits. Only the orbit and the two terminal zeros are used. -/
theorem end_separation {X Q L m M : ℕ} (hx : X < Q) (hx0 : 2*Q < 3*X)
    (hl : 3^L=2*Q+1) (hw : 9 ∣ X)
    (hav : ∀ i < L, 3*((3^i*X)%Q) < Q ∨ 2*Q ≤ 3*((3^i*X)%Q))
    (hm : 2 ≤ m) (hml : 2*m ≤ L)
    (hc : M+(3^m-1)^2/2 ≡ (3^m-1)^2*X [MOD 9*(3^m)^2]) :
    2*Q*M+4*Q < (3^m-1)^2*X ∨ (3^m-1)^2*X+2*Q < 2*Q*M := by
  by_contra! hne
  have hq : 0 < Q := by omega
  obtain ⟨w,hs,hd,he⟩ := avoids_read hx hav
  have heq : X=Nat.ofDigits 3 w := by
    have hrem : (3^L*X)%Q=X := remainder (b := X) hx (by rw [hl]; ring)
    rw [hrem,hl,add_mul,one_mul] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*Q) (by omega)
  obtain ⟨W,V,r,hsplit,hW,hV,hv,hr⟩ := end_split hd hs heq hml
  obtain ⟨a,hal,ha,ha'⟩ := avoids_read (n := m) hx (fun i hi => hav i (by omega))
  let Y := (3^m*X)%Q
  have hy : Y < Q := Nat.mod_lt _ hq
  have hy' : ∀ i < m, 3*((3^i*Y)%Q) < Q ∨ 2*Q ≤ 3*((3^i*Y)%Q) := by
    intro i hi
    unfold Y
    simp only [Nat.mul_mod_mod,← mul_assoc,← pow_add]
    exact hav _ (by omega)
  obtain ⟨b,hb0,hb,hb'⟩ := avoids_read hy hy'
  have hh : 9 ≤ 3^m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  have h9 : 3^m%9=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hm)
  have hodd : 3^m%2=1 := by
    rw [Nat.pow_mod]
    simp
  obtain ⟨hh0,i,hi,htop⟩ := end_top hh h9 hx0 hx hy (Nat.mod_lt _ hq) ha' hb' hne.1 hne.2
  refine end_carry_barrier hh h9 hodd hi hh0 ?_ ?_ hW hV (Nat.mod_eq_zero_of_dvd hw)
    (end_digit_pair ha) (end_digit_pair hb) hv hr hsplit htop hc
  · have hba := binary_bound a ha
    rwa [hal] at hba
  · have hbb := binary_bound b hb
    rwa [hb0] at hbb

private theorem end_root_low {H T x y F Q M : ℕ} (hH : H%2=1)
    (hQ : T^2=2*Q+1) (hy : y^2=x^2+Q)
    (hF : F=T*x+y ∨ F+y=T*x) (ht : 3 ≤ T) (hz : 9*H^2 ∣ T*x) (hz2 : 9*H^2 ∣ T^2)
    (he : (H-1)^2*F^2=(2*Q)^2*M) :
    M+(H-1)^2/2 ≡ (H-1)^2*x^2 [MOD 9*H^2] := by
  let K := 9*H^2
  have hq : (2*Q)^2 ≡ 1 [MOD K] := by
    have eq : (2*Q)^2=1+T^2*(2*Q-1) := by
      have h0 : 1 ≤ 2*Q := by nlinarith
      rw [hQ]
      have h1 : 2*Q=2*Q-1+1 := by omega
      generalize 2*Q-1=z at h1 ⊢
      rw [h1]; ring
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hz2 _)
  have hf : F^2 ≡ y^2 [MOD K] := by
    rcases hF with h|h
    · rw [h,add_comm]
      exact (show y+T*x ≡ y [MOD K] from Nat.add_modEq_left_iff.mpr hz).pow 2
    · have h1 : F^2+(F+y)*y=y^2+(F+y)*F := by ring
      have h2 : F+y ≡ 0 [MOD K] := Nat.modEq_zero_iff_dvd.mpr (by rw [h]; exact hz)
      have h3 := (h2.mul_right y).add_left (F^2)
      have h4 := (h2.mul_right F).add_left (y^2)
      rw [h1,zero_mul,add_zero] at h3
      rw [zero_mul,add_zero] at h4
      exact h3.symm.trans h4
  have hm : M ≡ (H-1)^2*y^2 [MOD K] := by
    have h := hq.mul_right M
    rw [one_mul,← he] at h
    exact h.symm.trans (hf.mul_left _)
  have h2 : 2 ∣ (H-1)^2 := dvd_pow (by omega : 2 ∣ H-1) (by decide)
  have he' : (H-1)^2*y^2+(H-1)^2/2=(H-1)^2*x^2+T^2*((H-1)^2/2) := by
    rw [hy,hQ]
    nlinarith only [congrArg (fun t => Q*t) (Nat.mul_div_cancel' h2)]
  refine (hm.add_right _).trans ?_
  rw [he']
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hz2 _)

private theorem end_root_close {H T x y F Q M : ℕ}
    (hT : 3*H^2 ≤ T) (hH : 1 ≤ H) (ht : 3 ≤ T)
    (hQ : T^2=2*Q+1) (hx : x^2 < Q) (hy : y^2=x^2+Q)
    (hF : F=T*x+y ∨ F+y=T*x) (he : (H-1)^2*F^2=(2*Q)^2*M) :
    (H-1)^2*x^2 ≤ 2*Q*M+4*Q ∧ 2*Q*M ≤ (H-1)^2*x^2+2*Q := by
  have hq : 0 < 2*Q := by omega
  have hx' : x ≤ T := by nlinarith
  have hy' : y ≤ T := by nlinarith
  have hxy : x*y ≤ T^2 := by simpa [pow_two] using Nat.mul_le_mul hx' hy'
  have hab : 2*T*x*y ≤ 2*T^3 := by
    nlinarith only [Nat.mul_le_mul_left (2*T) hxy]
  have h1 : F^2 ≤ 2*Q*x^2+3*T^3 ∧ 2*Q*x^2 ≤ F^2+3*T^3 := by
    have h3 := Nat.mul_le_mul_right (T^2) ht
    have h4 := congrArg (fun u => u*x^2) hQ
    rcases hF with hf|hf <;>
      have hh := congrArg (fun u => u^2) hf <;> constructor <;>
      nlinarith only [hh,h4,hab,h3,hQ,hy,hx,Nat.zero_le (T*x*y),Nat.zero_le (x^2),
        Nat.zero_le (y^2),Nat.zero_le (T^3)]
  have h2 : (H-1)^2*(3*T^3) ≤ (2*Q)^2 := by
    have h3 : H^2=(H-1+1)^2 := by rw [Nat.sub_add_cancel hH]
    have h4 : 3*(H-1)^2+1 ≤ T := by nlinarith only [h3,hT,Nat.zero_le (H-1)]
    have h5 := Nat.mul_le_mul_right (T^3) h4
    have h6 := congrArg (fun u => u^2) hQ
    have h7 : 2 ≤ Q := by nlinarith
    nlinarith only [h5,h6,h7,hQ,Nat.mul_le_mul_right (T^2) ht]
  have hu := Nat.mul_le_mul_left ((H-1)^2) h1.1
  have hv := Nat.mul_le_mul_left ((H-1)^2) h1.2
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hq <;>
    nlinarith only [hu,hv,h2,he,Nat.zero_le (Q^2)]

/-- Both signs are ruled out without a size bound for the multiplier,
    and without any condition on the prime factors of the length. -/
theorem end_no_return {n m x y F Q : ℕ} (hm : 2 ≤ m) (hkm : 2*m+1 ≤ n)
    (hs : (3^n)^2=2*Q+1)
    (hx : x^2 < Q) (hx0 : 2*Q < 3*x^2) (hy : y^2=x^2+Q)
    (hav : ∀ i < 2*n, 3*((3^i*x^2)%Q) < Q ∨ 2*Q ≤ 3*((3^i*x^2)%Q))
    (hF : F=3^n*x+y ∨ F+y=3^n*x) :
    ¬2*Q ∣ (3^m-1)*F := by
  rintro ⟨a,ha⟩
  have hl : 3^(2*n)=2*Q+1 := by rw [mul_comm 2 n,pow_mul,hs]
  have h3x := (low_digits (by omega : 0 < 2*n)
    (by rw [hl,hy];ring : 2*y^2+1=2*x^2+3^(2*n))).1
  have h9 : 9 ∣ x^2 := pow_dvd_pow_of_dvd h3x 2
  have ht : 3*(3^m)^2 ∣ 3^n := by
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_dvd_pow _ (by omega)
  have hT := Nat.le_of_dvd (by positivity : 0 < 3^n) ht
  have ht3 : 3 ≤ 3^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ n)
  have he : (3^m-1)^2*F^2=(2*Q)^2*a^2 := by rw [← mul_pow,ha,mul_pow]
  have hodd : 3^m%2=1 := by rw [Nat.pow_mod]; simp
  have hmul (a : ℕ) (ha : 3 ∣ a) : 9*(3^m)^2 ∣ 3^n*a := by
    rw [show 9*(3^m)^2=3*(3^m)^2*3 by ring]
    exact Nat.mul_dvd_mul ht ha
  have hlow := end_root_low hodd hs hy hF ht3 (hmul x h3x)
    (by rw [pow_two (3^n)]; exact hmul _ (dvd_pow_self 3 (by omega))) he
  have hclose := end_root_close hT (Nat.one_le_pow m 3 (by decide)) ht3 hs hx hy hF he
  exact (end_separation hx hx0 hl h9 hav hm (by omega) hlow).elim
    hclose.1.not_gt hclose.2.not_gt
def RootShape (u v q g : ℕ) : Prop :=
  0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧
    2*q < 3*u^2 ∧ u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1

private def CBlock : ℕ → ℤ → Prop
  | 0, x => x=0
  | h+1, x => ∃ y d : ℤ, CBlock h y ∧ 0 ≤ d ∧ d ≤ 1 ∧ x=3*y+d

private theorem cubic_read {w : List ℕ} (hw : ∀ d ∈ w, d ≤ 1) :
    CBlock w.length ((Nat.ofDigits 3 w : ℕ)) := by
  induction w with
  | nil => simp [CBlock,Nat.ofDigits]
  | cons a w ih =>
    rw [List.length_cons,CBlock]
    refine ⟨(Nat.ofDigits 3 w : ℕ),a,ih (by exact fun d hd => hw d (by simp [hd])),
      by omega,by exact_mod_cast hw a (by simp),?_⟩
    rw [Nat.ofDigits_cons]
    push_cast
    ring

private theorem cubic_size {h : ℕ} {x : ℤ} (hx : CBlock h x) :
    0 ≤ x ∧ 2*x < 3^h ∧ (x%3=0 ∨ x%3=1) := by
  induction h generalizing x with
  | zero => simp [CBlock] at hx; simp [hx]
  | succ h ih =>
    rw [CBlock] at hx
    obtain ⟨y,d,hy,hd,hd',he⟩ := hx
    obtain ⟨hlo,hhi,_⟩ := ih hy
    rw [pow_succ]
    omega

private theorem cubic_cut {i j : ℕ} {x : ℤ} (hx : CBlock (i+j) x) :
    ∃ a b : ℤ, CBlock i a ∧ CBlock j b ∧ x=a+3^i*b := by
  induction i generalizing x with
  | zero => exact ⟨0,x,by simp [CBlock],by simpa using hx,by ring⟩
  | succ i ih =>
    rw [Nat.succ_add,CBlock] at hx
    obtain ⟨y,d,hy,hd,hd',he⟩ := hx
    obtain ⟨a,b,ha,hb,heq⟩ := ih hy
    refine ⟨3*a+d,b,?_,hb,?_⟩
    · rw [CBlock]; exact ⟨a,d,ha,hd,hd',rfl⟩
    · rw [he,heq,pow_succ]; ring

private theorem cubic_comp {h : ℕ} {x R : ℤ} (hx : CBlock h x) (he : 2*R+1=3^h) :
    CBlock h (R-x) := by
  induction h generalizing x R with
  | zero => simp [CBlock] at hx ⊢; rw [pow_zero] at he; omega
  | succ h ih =>
    rw [CBlock] at hx ⊢
    obtain ⟨y,d,hy,hd,hd',heq⟩ := hx
    rw [pow_succ] at he
    refine ⟨(R/3)-y,1-d,ih hy (by omega),by omega,by omega,by omega⟩

private theorem cubic_double {h : ℕ} {x y z : ℤ}
    (hx : CBlock h x) (hy : CBlock h y) (hz : CBlock h z) (he : x+y=2*z) :
    x=z ∧ y=z := by
  induction h generalizing x y z with
  | zero => simp [CBlock] at hx hy hz; omega
  | succ h ih =>
    rw [CBlock] at hx hy hz
    obtain ⟨a,d,ha,_,_,_⟩ := hx
    obtain ⟨b,e,hb,_,_,_⟩ := hy
    obtain ⟨c,f,hc,_,_,_⟩ := hz
    have := ih ha hb hc (by omega)
    omega

private theorem cubic_near {h : ℕ} {x y z : ℤ} (hh : 0 < h)
    (hx : CBlock h x) (hy : CBlock h y) (hz : CBlock h z)
    (he : x+y=2*z-1) (hz3 : z%3=1) :
    y=z ∨ y=z-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [CBlock] at hx hy hz
  obtain ⟨a,d,ha,_,_,_⟩ := hx
  obtain ⟨b,e,hb,_,_,_⟩ := hy
  obtain ⟨c,f,hc,_,_,_⟩ := hz
  have := cubic_double ha hb hc (by omega)
  omega

private theorem cubic_low {h r : ℕ} {a b F N : ℤ}
    (ha : CBlock h a) (hb : CBlock h b) (hf : CBlock h F)
    (he : a+b=2*F-2) (hr : r < h) (hN : N=3^r) (hn : 1 < N) (ho : N%2=1)
    (hu : ∃ u : ℤ, F=N*u ∧ u%3=1) :
    2*(F-b-1)=N-1 ∨ 2*(F-b-1)=1-N ∨
    2*(F-b-1)=N+1 ∨ 2*(F-b-1)= -N-1 := by
  obtain ⟨u,hu,hu3⟩ := hu
  have hh := Nat.add_sub_of_le hr.le
  rw [← hh] at ha hb hf
  obtain ⟨a0,a1,ha0,ha1,hA⟩ := cubic_cut ha
  obtain ⟨b0,b1,hb0,hb1,hB⟩ := cubic_cut hb
  obtain ⟨f0,f1,hf0,hf1,hF⟩ := cubic_cut hf
  have ha' := cubic_size ha0
  have hb' := cubic_size hb0
  have hf' := cubic_size hf0
  rw [← hN] at ha' hb' hf' hA hB hF
  have hi : f1=u := by
    rcases lt_trichotomy f1 u with h|h|h
    · nlinarith only [hu,hF,hf'.2.1,hn,mul_le_mul_of_nonneg_left
        (by omega : f1+1 ≤ u) (by omega : 0 ≤ N)]
    · exact h
    · nlinarith only [hu,hF,hf'.1,hn,mul_lt_mul_of_pos_left h (by omega : 0 < N)]
  subst f1
  have ht : a1+b1=2*u-1 := by
    by_contra! hh'
    rcases (show a1+b1 ≤ 2*u-2 ∨ 2*u ≤ a1+b1 by omega) with h|h
    · nlinarith only [he,hu,hA,hB,hn,ha'.2.1,hb'.2.1,
        mul_le_mul_of_nonneg_left h (by omega : 0 ≤ N)]
    · nlinarith only [he,hu,hA,hB,ha'.1,hb'.1,
        mul_le_mul_of_nonneg_left h (by omega : 0 ≤ N)]
  have hs : a0+b0=N-2 := by nlinarith only [he,hA,hB,hu,congrArg (N*·) ht]
  have hbb : 2*b0=N-1 ∨ 2*b0=N-3 := by
    omega
  rcases cubic_near (by omega) ha1 hb1 hf1 ht hu3 with h|h <;> rw [h] at hB
  · omega
  · rw [mul_sub,mul_one] at hB
    omega

private theorem cubic_high {h : ℕ} {P R H W B Z c F J U : ℤ}
    (hp : P=3^h) (hp3 : P%3=0) (hr : 2*R+1=P)
    (hw : CBlock h W) (hb : CBlock h B) (hz : CBlock h Z)
    (hh : H%3=W%3) (hd : H ≤ Z+1 ∧ Z ≤ H+1)
    (hf : 0 ≤ F) (hj : 0 ≤ J) (hu : U ≤ R)
    (hc : 0 ≤ c ∧ c ≤ 1) (he : U+P*c=2*F+J+R-1)
    (hn : F=0 → J ≤ 1 → H ≠ Z) (ht : B+P=H+W+Z+R+c) :
    W+Z=R ∧ ((c=0 ∧ F=0 ∧ J ≤ 1 ∧ H%3=1) ∨ c=1) := by
  have hmr : R%3=1 := by omega
  have hw3 := (cubic_size hw).2.2
  have hb3 := (cubic_size hb).2.2
  have hz3 := (cubic_size hz).2.2
  have hc0 : c=0 → F=0 ∧ J ≤ 1 := by
    intro hc'
    rw [hc',mul_zero] at he
    omega
  have hdiff : H ≠ Z := by
    intro h'
    by_cases h0 : c=0
    · exact hn (hc0 h0).1 (hc0 h0).2 h'
    omega
  have hcomp := cubic_comp hw (by rw [hr,hp] : 2*R+1=3^h)
  have hh0 : 0 < h := by
    by_contra! ht'
    rw [show h=0 by omega,pow_zero] at hp
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hh0.ne'
  have ho : (R-W)%3=Z%3 ∧ B%3+(R-W)%3=2*(Z%3)+(H-Z)+c-1 := by
    clear * - hp3 hr hmr hw3 hb3 hz3 hh hd hc ht hdiff
    omega
  have hrz : R-W=Z := by
    rw [hk,CBlock] at hb hz hcomp
    obtain ⟨b,d,hb',_,_,_⟩ := hb
    obtain ⟨z,e,hz',_,_,_⟩ := hz
    obtain ⟨u,f,hu',_,_,_⟩ := hcomp
    have := cubic_double hb' hu' hz' (by omega)
    omega
  refine ⟨by omega,?_⟩
  by_cases h0 : c=0
  · obtain ⟨hf0,hj1⟩ := hc0 h0
    exact .inl ⟨h0,hf0,hj1,by omega⟩
  · exact .inr (by omega)

private theorem cubic_gap {A D K : ℤ} (ha : 0 < A)
    (hlo : A < 4*D) (hhi : 8*D < 7*A) (he : 2*K^2=2*D^2+A^2) :
    A < 4*(|K|-D) ∧ 2*(|K|-D) < A ∧ 8*|K| < 9*A := by
  rw [← sq_abs K] at he
  have hK := abs_nonneg K
  have hd : 0 < D := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    nlinarith only [he,mul_lt_mul_of_pos_right hhi ha,
      mul_self_le_mul_self (by omega : 0 ≤ 4*|K|) (by omega : 4*|K| ≤ A+4*D)]
  · by_contra! h
    nlinarith only [he,mul_lt_mul_of_pos_right hlo ha,
      mul_self_le_mul_self (by omega : 0 ≤ 2*D+A) (by omega : 2*D+A ≤ 2*|K|)]
  · by_contra! h
    nlinarith only [he,mul_self_le_mul_self (by omega : 0 ≤ 9*A) h,
      mul_self_lt_mul_self (by omega : 0 ≤ 8*D) hhi]

private theorem cubic_final {P A D X V : ℤ} (ha : 0 < A) (hA : A=P^2-1)
    (hlo : A < 4*D) (hhi : 8*D < 7*A) (he : 2*(P*D-A*X)^2=2*D^2+A^2)
    (hv : V=1 ∨ V=3 ∨ 9 ≤ V) (hvx : V ∣ X) (hvp : V ∣ P)
    (hret : A ∣ (P-V)*D) : False := by
  let K := P*D-A*X
  change 2*K^2=2*D^2+A^2 at he
  obtain ⟨hl,hu,hk⟩ := cubic_gap ha hlo hhi he
  have hka : A ∣ K-V*D := by
    rw [show K-V*D=(P-V)*D-A*X by unfold K; ring]
    exact dvd_sub hret (dvd_mul_right _ _)
  have hbd := le_abs_self K
  have hbn := neg_le_abs K
  have hVC : V ∣ K := dvd_sub (dvd_mul_of_dvd_left hvp D) (dvd_mul_of_dvd_right hvx A)
  obtain ⟨b,hb⟩ := hka
  rcases hv with h|h|h
  · rw [h,one_mul] at hb
    have h1 : -2 < b := by
      by_contra! ht
      nlinarith only [hb,hbn,hhi,hk,mul_le_mul_of_nonneg_left ht ha.le]
    have h2 : b < 1 := by
      by_contra! ht
      nlinarith only [hb,hbd,hlo,hk,ha,mul_le_mul_of_nonneg_left ht ha.le]
    rcases (show b = -1 ∨ b=0 by omega) with hb'|hb' <;> rw [hb'] at hb <;>
      nlinarith
  · rw [h] at hret hb
    have h8 : A ∣ 8*D := by
      rw [show 8*D=A*D-(P+3)*((P-3)*D) by rw [hA]; ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hret _)
    have h8k : A ∣ 8*K := by
      rw [show 8*K=P*(8*D)-A*(8*X) by unfold K; ring]
      exact dvd_sub (dvd_mul_of_dvd_right h8 _) (dvd_mul_right _ _)
    have hab : A ∣ 8*|K| := by
      rcases le_total 0 K with h|h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h,mul_neg]; exact dvd_neg.mpr h8k
    obtain ⟨s,hs⟩ := dvd_sub hab h8
    obtain ⟨t,ht⟩ := dvd_add hab h8
    have h3 : s=3 := by
      by_contra! h
      rcases (show s ≤ 2 ∨ 4 ≤ s by omega) with h'|h'
      · nlinarith only [hs,hl,mul_le_mul_of_nonneg_left h' ha.le]
      · nlinarith only [hs,hu,mul_le_mul_of_nonneg_left h' ha.le]
    have heq : s*t=32 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
      rw [show A^2*(s*t)=(A*s)*(A*t) by ring,← hs,← ht]
      rw [← sq_abs K] at he
      nlinarith only [he]
    rw [h3] at heq
    omega
  · have hvb : V ∣ b := by
      have h1 : V ∣ A*b := by rw [← hb]; exact dvd_sub hVC (dvd_mul_right _ _)
      rw [show b=P*(P*b)-A*b by rw [hA]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hvp _) h1
    obtain ⟨k,hk'⟩ := hvb
    have hke : K=V*(D+A*k) := by rw [hk'] at hb; linarith only [hb]
    rcases (show 0 ≤ k ∨ k ≤ -1 by omega) with h'|h'
    · have h1 := mul_nonneg ha.le h'
      nlinarith only [hke,hk,hlo,hbd,mul_le_mul_of_nonneg_right h (by omega : 0 ≤ D+A*k),h1,ha]
    · have h1 := mul_le_mul_of_nonneg_left h' ha.le
      nlinarith only [hke,hk,hhi,hbn,mul_le_mul_of_nonneg_right h (by nlinarith : 0 ≤ -(D+A*k)),h1,ha]

private theorem cubic_fold {h m : ℕ} {P N A D X : ℤ}
    (hm : 0 < m) (hmh : m ≤ h) (hp : P=(3:ℤ)^h) (hn : N=(3:ℤ)^(2*m))
    (hA : A=P^2-1) (hdiv : A ∣ (N-1)*D) (hx : (3:ℤ)^m ∣ X) :
    ∃ V : ℤ, (V=1 ∨ V=3 ∨ 9 ≤ V) ∧ V ∣ X ∧ V ∣ P ∧ A ∣ (P-V)*D := by
  let r := h%(2*m)
  have hr : r < 2*m := Nat.mod_lt h (by omega)
  have hrh : r ≤ h := Nat.mod_le _ _
  have hpow (i : ℕ) (hi : 2*m ∣ i) : A ∣ ((3:ℤ)^i-1)*D := by
    obtain ⟨k,hk⟩ := hi
    rw [hk,pow_mul,← hn]
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,show (N^k*N-1)*D=N*((N^k-1)*D)+(N-1)*D by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih _) hdiv
  obtain ⟨d,hd,hrd⟩ : ∃ d : ℕ, d ≤ m ∧ A ∣ (P-3^d)*D := by
    by_cases hh : r ≤ m
    · have h1 : 2*m ∣ h-r := Nat.dvd_sub_mod _
      refine ⟨r,hh,?_⟩
      have h2 := dvd_mul_of_dvd_right (hpow _ h1) ((3:ℤ)^r)
      rw [show (3:ℤ)^r*((3^(h-r)-1)*D)=(3^r*3^(h-r)-3^r)*D by ring,
        ← pow_add,Nat.add_sub_of_le hrh,← hp] at h2
      exact h2
    · let d := 2*m-r
      have h1 : 2*m ∣ h+d := by
        rw [show h+d=(h-r)+2*m by unfold d; omega]
        exact dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)
      have h2 := hpow _ h1
      rw [pow_add,← hp] at h2
      refine ⟨d,by unfold d; omega,?_⟩
      rw [show (P-3^d)*D=A*(3^d*D)-P*((P*3^d-1)*D) by rw [hA]; ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h2 _)
  refine ⟨3^d,?_,dvd_trans (pow_dvd_pow _ hd) hx,by rw [hp]; exact pow_dvd_pow _ (hd.trans hmh),hrd⟩
  by_cases h : d=0
  · left; simp [h]
  by_cases h1 : d=1
  · right; left; simp [h1]
  exact Or.inr (Or.inr (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (by omega : 2 ≤ d)))

private theorem cubic_eq {P a b : ℤ}
    (h : P ∣ a-b) (h1 : a < b+P) (h2 : b < a+P) : a=b := by
  obtain ⟨k,hk⟩ := h
  rcases lt_trichotomy k 0 with ht|ht|ht
  · nlinarith only [h1,h2,hk,mul_le_mul_of_nonneg_left
      (by omega : k ≤ -1) (by omega : 0 ≤ P)]
  · rw [ht,mul_zero] at hk; omega
  · nlinarith only [h1,h2,hk,mul_le_mul_of_nonneg_left
      (by omega : 1 ≤ k) (by omega : 0 ≤ P)]

private theorem cubic_scale {P T S x y C X A : ℤ}
    (hp : 3 ≤ P) (hT : T=P^3) (hS : S=P^4+P^2+1) (hA : A=P^2-1)
    (hx : 0 < x) (hy : 0 < y) (hlo : T^2-1 < 3*x^2) (hhi : 2*x^2 < T^2-1)
    (he : 2*y^2=2*x^2+T^2-1) (hc : S*C=T*x+y ∨ S*C=T*x-y)
    (hX : X=x-P*C) :
    P^2 < 2*|x-P^2*X| ∧ |x-P^2*X| < P^2 ∧
    2*(C-P*X)^2=2*X^2+A ∧ 4*x < 3*P^3 ∧ P^3 < 2*x := by
  have hp2 : 9 ≤ P^2 := by nlinarith
  have hp4 : 81 ≤ P^4 := by nlinarith only [hp2,sq_nonneg (P^2-9)]
  have ht : 27 ≤ T := by nlinarith only [hT,mul_le_mul_of_nonneg_right hp2 (by omega : 0 ≤ P),hp]
  have hsp : 0 < S := by omega
  have ht2 : 9*P^4 ≤ T^2 := by
    rw [hT]; nlinarith only [mul_le_mul_of_nonneg_right hp2 (by positivity : 0 ≤ P^4)]
  have hx1 : 4*x < 3*T := by nlinarith
  have hx2 : T < 2*x := by nlinarith
  have hy1 : 3*T < 4*y := by nlinarith
  have hy2 : y < T := by nlinarith
  have hsmall : P^2+T < P^4 := by
    rw [hT]; nlinarith only [hp2,mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ P^3),
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ P^2)]
  have hps : S*P^2=T^2+P^4+P^2 := by rw [hS,hT]; ring
  have hpm : S*(x-P^2*X)=x+T*y ∨ S*(x-P^2*X)=x-T*y := by
    have h1 : S*(x-P^2*X)=x+T*(S*C-T*x) := by rw [hX,hS,hT]; ring
    rw [h1]; rcases hc with h|h <;> rw [h] <;> [left;right] <;> ring
  have hemp : S*|x-P^2*X|=|S*(x-P^2*X)| := by rw [abs_mul,abs_of_pos hsp]
  have hsmall' : |S*(x-P^2*X)| < S*P^2 := by
    have h1 := mul_lt_mul_of_pos_left hy2 (by omega : 0 < T)
    have h2 : 0 < T*y := by positivity
    rw [abs_lt,hps]
    rcases hpm with h|h <;> constructor <;> nlinarith only [h,h1,h2,hx,hx1,hsmall,hp2]
  have hbig : S*P^2 < 2*|S*(x-P^2*X)| := by
    have h1 := mul_lt_mul_of_pos_left hy1 (by omega : 0 < T)
    have h2 := le_abs_self (S*(x-P^2*X))
    have h3 := neg_le_abs (S*(x-P^2*X))
    rcases hpm with h|h <;> nlinarith only [h,h1,h2,h3,hps,hx1,hx,hsmall,ht2,hp4]
  rw [← hemp] at hsmall' hbig
  have hsq : (S*C-T*x)^2=y^2 := by rcases hc with h|h <;> rw [h] <;> ring
  have hf : 2*(C-P*X)^2=2*X^2+A := by
    apply mul_left_cancel₀ hsp.ne'
    have hid : S*(2*(C-P*X)^2-(2*X^2+A))=2*(S*C-T*x)^2-2*x^2-T^2+1 := by
      rw [hX,hA,hS,hT]; ring
    rw [mul_sub] at hid
    linarith only [hid,hsq,he]
  exact ⟨lt_of_mul_lt_mul_left (by rw [mul_left_comm S 2]; exact hbig) hsp.le,
    lt_of_mul_lt_mul_left hsmall' hsp.le,hf,by omega,by omega⟩

private theorem cubic_bounds {P x C X A : ℤ}
    (hp : 3 ≤ P) (hp3 : P%3=0) (hpo : P%2=1) (hx3 : x%3=0)
    (hA : A=P^2-1) (hX : X=x-P*C)
    (hs : |x-P^2*X| < P^2) (hsq : 2*(C-P*X)^2=2*X^2+A)
    (hx : P^3 < 2*x) (hhi : 2*x^2 < (P^3)^2-1) :
    9 ≤ P ∧ 3 ≤ X ∧ X%3=0 ∧ 2*P-4 < 4*X ∧ 4*X ≤ 3*P+2 := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hs
  have hx3' : X%3=0 := by rw [hX,Int.sub_emod,Int.mul_emod,hp3,hx3]; norm_num
  have hl : P < 2*X+2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg P)
    nlinarith only [hx,h2]
  have hx' : 3 ≤ X := by omega
  have ha : 0 < A := by nlinarith only [hp,hA,sq_nonneg (P-3)]
  have hY : X < |C-P*X| := by
    by_contra! ht
    nlinarith only [hsq,ha,sq_abs (C-P*X),sq_le_sq' (by linarith [abs_nonneg (C-P*X)] :
      -X ≤ |C-P*X|) ht]
  have ha' : 4*X+2 ≤ A := by
    have ht : X+1 ≤ |C-P*X| := by omega
    nlinarith only [hsq,sq_abs (C-P*X),mul_self_le_mul_self (by omega : 0 ≤ X+1) ht]
  have hp9 : 9 ≤ P := by
    by_contra! ht
    have : P=3 := by omega
    rw [this] at hA
    omega
  refine ⟨hp9,hx',hx3',by omega,?_⟩
  by_contra! ht
  have h4 : P^2*(3*P-1) < 4*x := by
    nlinarith only [h1,mul_le_mul_of_nonneg_left (by omega : 3*P+3 ≤ 4*X) (sq_nonneg P)]
  have h5 : 8*P^2 ≤ (3*P-1)^2 := by nlinarith only [hp9,sq_nonneg (P-9)]
  nlinarith only [mul_self_le_mul_self (mul_nonneg (sq_nonneg P) (by omega)) h4.le,
    mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ P^4),hhi]

private theorem cubic_close {P x X F H J Z e : ℤ}
    (hp : 9 ≤ P) (hx : 3 ≤ X) (hx' : 4*X ≤ 3*P+2) (ht : 4*x < 3*P^3)
    (hsm : |x-P^2*X| < P^2) (hbg : P^2 < 2*|x-P^2*X|)
    (hf : 0 ≤ F ∧ 2*F < P) (hj : 0 ≤ J ∧ 2*J < P) (he : 0 ≤ e ∧ 2*e < P^4)
    (hX : X^2=F+P*H) (hx2 : x^2=P^4*(J+P*Z)+e) :
    (H ≤ Z+1 ∧ Z ≤ H+1) ∧ (F=0 → J ≤ 1 → H ≠ Z) := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hsm
  have h4 : 0 < P^4 := by positivity
  have hl : 0 < P^2*(X-1) := by
    have : 0 < X-1 := by omega
    positivity
  have hl' : P^2*(X-1) < x := by linarith
  have hxpos := lt_trans hl hl'
  have h3 : 3*P^2 < x+P^2*X := by
    nlinarith only [hxpos,mul_le_mul_of_nonneg_left hx (sq_nonneg P)]
  have hb : 3*P^4 < 2*|x^2-P^4*X^2| := by
    rw [show x^2-P^4*X^2=(x-P^2*X)*(x+P^2*X) by ring,abs_mul,
      abs_of_pos (by linarith [sq_nonneg P] : 0 < x+P^2*X)]
    nlinarith only [mul_lt_mul_of_pos_left hbg (by linarith [sq_nonneg P] : 0 < x+P^2*X),
      mul_le_mul_of_nonneg_left h3.le (sq_nonneg P)]
  have hu : 2*(x^2-P^4*X^2) < 3*P^5 := by
    nlinarith only [mul_lt_mul_of_pos_right h2 hxpos,sq_nonneg (x-P^2*X),
      mul_le_mul_of_nonneg_left ht.le (sq_nonneg P)]
  have hd : 2*(P^4*X^2-x^2) < 3*P^5 := by
    nlinarith only [mul_self_lt_mul_self hl.le hl',mul_le_mul_of_nonneg_left hx' h4.le]
  have hr : x^2-P^4*X^2=P^4*(J-F+P*(Z-H))+e := by rw [hx2,hX]; ring
  constructor
  · constructor
    · by_contra! hn
      have hu' : 2*(J-F+P*(Z-H)) ≤ -3*P-1 := by
        nlinarith only [hj.2,hf.1,mul_le_mul_of_nonneg_left (by omega : Z-H ≤ -2) (by omega : 0 ≤ P)]
      nlinarith only [he.2,hr,hd,mul_le_mul_of_nonneg_left hu' h4.le]
    · by_contra! hn
      have hu' : 3*P+1 ≤ 2*(J-F+P*(Z-H)) := by
        nlinarith only [hf.2,hj.1,mul_le_mul_of_nonneg_left (by omega : 2 ≤ Z-H) (by omega : 0 ≤ P)]
      nlinarith only [he.1,hr,hu,h4,mul_le_mul_of_nonneg_left hu' h4.le]
  · intro hf0 hj' hh
    rw [hf0,hh,sub_self,mul_zero,add_zero,sub_zero] at hr
    rw [hr,abs_of_nonneg (add_nonneg (mul_nonneg h4.le hj.1) he.1)] at hb
    nlinarith only [hb,he.2,mul_le_mul_of_nonneg_left hj' h4.le]

private theorem cubic_join {P R M f g j F W U B J Z H C X x : ℤ}
    (hp : 9 ≤ P) (hr : 2*R+1=P) (hm : 2*M=P^2-1)
    (hf : 0 ≤ f ∧ f ≤ M) (hg : 0 ≤ g ∧ g ≤ M) (hj : 0 ≤ j ∧ j ≤ M)
    (hF : 0 ≤ F ∧ F ≤ R) (hU : 0 ≤ U ∧ U ≤ R) (hJ : 0 ≤ J ∧ J ≤ R)
    (hX : 0 < X^2 ∧ X^2 ≤ M) (hX' : X^2=F+P*H)
    (hf' : f=F+P*W) (hg' : g=U+P*B) (hj' : j=J+P*Z)
    (he : x^2=f+P^2*(g+P^2*j)) (hC : x^2+M=(P^2+1)*C^2+P^2*X^2) :
    (W+Z=R → C^2=(P^2-1)*j+F+J-R-1) ∧
    ∃ c : ℤ, (0 ≤ c ∧ c ≤ 1) ∧ U+P*c=2*F+J+R-1 ∧ B+P=H+W+Z+R+c := by
  let q := g+P^2*j-C^2-X^2
  have hq : C^2=f+M+P^2*q := by unfold q; linear_combination he - hC
  have ht : g+(P^2+1)*(j-q)=f+j+M+X^2 := by
    have : g+P^2*j=q+C^2+X^2 := by unfold q; ring
    linear_combination this + hq
  have h1 : j-q=1 := by
    have hp' : 0 < P^2+1 := by positivity
    have hpos := (mul_pos_iff_of_pos_left hp').mp
      (by omega : 0 < (P^2+1)*(j-q))
    have hlt : j-q < 2 := by
      apply lt_of_mul_lt_mul_left _ hp'.le
      linarith only [ht,hf.2,hg.1,hj.2,hX.2,hm]
    omega
  have hm' : M=R+P*R := by nlinarith only [hm,hr,congrArg (P*·) hr]
  have hsum : g+(P^2+1)=f+j+M+X^2 := by rw [h1,mul_one] at ht; exact ht
  have hc : U+P*(B+P-H-W-Z-R)=2*F+J+R-1 := by
    rw [hf',hg',hj',hm',hX'] at hsum
    linear_combination hsum
  constructor
  · intro hw
    rw [show q=j-1 by omega,hf'] at hq
    rw [show W=R-Z by omega] at hq
    linear_combination hq + hj' + hm - hm'
  · refine ⟨B+P-H-W-Z-R,?_,hc,by ring⟩
    constructor
    · by_contra! hn
      nlinarith only [hc,hF.1,hJ.1,hU.2,hr,hp,mul_le_mul_of_nonneg_left
        (by omega : B+P-H-W-Z-R ≤ -1) (by omega : 0 ≤ P)]
    · by_contra! hn
      nlinarith only [hc,hF.2,hJ.2,hU.1,hr,mul_le_mul_of_nonneg_left
        (by omega : 2 ≤ B+P-H-W-Z-R) (by omega : 0 ≤ P)]

private theorem cubic_power {X : ℤ} (hx : 3 ≤ X) (hx3 : X%3=0) :
    ∃ (m : ℕ) (l : ℤ), 0 < m ∧ X=3^m*l ∧ l^2%3=1 ∧ (3:ℤ)^(2*m)%4=1 := by
  obtain ⟨m,l,hl,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show X.toNat ≠ 0 by omega) 3 (by decide)
  have h1 : (l:ℤ)%3≠0 := by omega
  have h2 : X=3^m*(l:ℤ) := by
    have h' : (X.toNat:ℤ)=3^m*(l:ℤ) := by exact_mod_cast h
    omega
  have h3 : (l:ℤ)^2%3=1 := by
    rw [sq,Int.mul_emod]
    rcases (show (l:ℤ)%3=1 ∨ (l:ℤ)%3=2 by omega) with hh|hh <;> rw [hh] <;> norm_num
  refine ⟨m,l,?_,h2,h3,?_⟩
  · by_contra! hm
    rw [show m=0 by omega,pow_zero,one_mul] at h2
    omega
  · clear * - m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.mul_succ,pow_add,Int.mul_emod,ih]
      norm_num

private theorem cubic_residue {h r : ℕ} {N l P R F H J U c C j : ℤ}
    (hp : P=(3:ℤ)^h) (hp' : 9 ≤ P) (hr : 2*R+1=P)
    (hN : N=3^r) (hn : 1 < N) (hn4 : N%4=1)
    (hl : l^2%3=1) (hX : N*l^2=F+P*H)
    (hf : CBlock h F) (hu : CBlock h U) (hj : CBlock h J)
    (he : U+P*c=2*F+J+R-1)
    (hc : (c=0 ∧ F=0 ∧ J ≤ 1 ∧ H%3=1) ∨ c=1)
    (hC : C^2=(P^2-1)*j+F+J-R-1) (heven : C%2=0) :
    r ≤ h ∧ (2*C^2=2*(P^2-1)*j+(N-1) ∨ 2*C^2=2*(P^2-1)*j-(N-1)) := by
  have hf' := cubic_size hf
  have hj' := cubic_size hj
  rw [← hp] at hf' hj'
  have hlt (hg : h ≤ r) : F=0 := by
    obtain ⟨k,hk⟩ : P ∣ N := by rw [hp,hN]; exact pow_dvd_pow _ hg
    apply cubic_eq (P:=P) _ (by omega) (by omega)
    exact ⟨k*l^2-H,by rw [hk] at hX; nlinarith only [hX]⟩
  have ht : r ≤ h ∧ (2*(F+J-R-1)=N-1 ∨ 2*(F+J-R-1)=1-N ∨
      2*(F+J-R-1)=N+1 ∨ 2*(F+J-R-1)= -N-1) := by
    rcases hc with ⟨_,hf0,hj1,hh⟩|hc1
    · have heq : r=h := by
        rcases lt_trichotomy r h with ht|ht|ht
        · obtain ⟨k,hk⟩ : N*3 ∣ P := by
            rw [hN,hp,← pow_succ]; exact pow_dvd_pow _ ht
          have heq : l^2=3*(k*H) := by
            apply mul_left_cancel₀ (by omega : N ≠ 0)
            rw [hf0,hk] at hX
            nlinarith only [hX]
          omega
        · exact ht
        · obtain ⟨k,hk⟩ : P*3 ∣ N := by
            rw [hN,hp,← pow_succ]; exact pow_dvd_pow _ ht
          have heq : H=3*(k*l^2) := by
            apply mul_left_cancel₀ (by omega : P ≠ 0)
            rw [hf0,hk] at hX
            nlinarith only [hX]
          omega
      have : N=P := by rw [hN,hp,heq]
      omega
    · rw [hc1,mul_one] at he
      have hb := cubic_comp hj (by rw [hr,hp] : 2*R+1=3^h)
      have hb0 := (cubic_size hb).1
      have hu0 := (cubic_size hu).1
      have h1 : r < h := by by_contra! h1; have := hlt h1; omega
      obtain ⟨k,hk⟩ : N*3 ∣ P := by
        rw [hN,hp,← pow_succ]; exact pow_dvd_pow _ h1
      have h2 := cubic_low hu hb hf (by omega) h1 hN hn (by omega)
        ⟨l^2-3*(k*H),by rw [hk] at hX; nlinarith only [hX],by omega⟩
      omega
  have hpp : (P^2-1)%2=0 := by rw [Int.sub_emod,sq,Int.mul_emod,show P%2=1 by omega]; norm_num
  have hpj : ((P^2-1)*j)%2=0 := by rw [Int.mul_emod,hpp]; norm_num
  have hcc : C^2%2=0 := by rw [sq,Int.mul_emod,heven]; norm_num
  rw [show 2*(P^2-1)*j=2*((P^2-1)*j) by ring]
  omega

private theorem cubic_finish {h m : ℕ} {P X C j N : ℤ}
    (hp : P=3^h) (hp9 : 9 ≤ P)
    (hx : 3 ≤ X) (hx' : 2*P-4 < 4*X) (hx2 : 2*X^2 < P^2)
    (hs : 2*(C-P*X)^2=2*X^2+(P^2-1))
    (hm : 0 < m) (hmh : 2*m ≤ h) (hn : N=3^(2*m)) (hd : (3:ℤ)^m ∣ X)
    (hc : 2*C^2=2*(P^2-1)*j+(N-1) ∨ 2*C^2=2*(P^2-1)*j-(N-1)) : False := by
  let A := P^2-1
  let D := 2*P*X-C
  have ha : 0 < A := by unfold A; nlinarith
  have he : 2*C*D=A*(2*X^2-1) := by unfold A D; linear_combination -hs
  have hk : 2*(P*D-A*X)^2=2*D^2+A^2 := by
    unfold A D; linear_combination (P^2-1)*hs
  have hdv : A ∣ (N-1)*D := by
    have h1 : A ∣ 2*C^2*D := by
      rw [show 2*C^2*D=C*(2*C*D) by ring,he]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have h2 : A ∣ 2*A*j*D :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    change 2*C^2=2*A*j+(N-1) ∨ 2*C^2=2*A*j-(N-1) at hc
    rcases hc with h|h
    · rw [h,add_mul] at h1; exact (dvd_add_right h2).mp h1
    · rw [h,sub_mul] at h1; exact (dvd_sub_right h2).mp h1
  have hx4 : 4*X < 3*P := by nlinarith
  have hY : -P < C-P*X ∧ C-P*X < P := by constructor <;> nlinarith
  have hlo : A < 4*D := by
    unfold A D
    nlinarith only [hp9,hY.2,sq_nonneg (P-9),mul_lt_mul_of_pos_left hx' (by omega : 0 < P)]
  have hhi : 8*D < 7*A := by
    unfold A D
    nlinarith only [hp9,hY.1,sq_nonneg (P-9),mul_lt_mul_of_pos_left hx4 (by omega : 0 < P)]
  obtain ⟨V,hv,hvx,hvp,hr⟩ := cubic_fold hm (by omega : m ≤ h) hp hn rfl hdv hd
  exact cubic_final ha rfl hlo hhi hk hv hvx hvp hr

private theorem cubic_even {P X C : ℤ} (hp : P%2=1)
    (hs : 2*(C-P*X)^2=2*X^2+(P^2-1)) : C%2=0 := by
  have h1 : P^2%4=1 := by
    rw [sq,Int.mul_emod]
    rcases (show P%4=1 ∨ P%4=3 by omega) with h|h <;> rw [h] <;> norm_num
  have h2 (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> norm_num
  have h3 := h2 (C-P*X)
  rw [Int.sub_emod C,Int.mul_emod P,hp] at h3
  have := h2 X
  omega

private theorem cubic_blocks {h : ℕ} {P X x C : ℤ}
    (hp : P=3^h) (hp9 : 9 ≤ P) (hp2 : P%2=1) (hp3 : P%3=0)
    (hx : 3 ≤ X) (hx3 : X%3=0) (hx' : 2*P-4 < 4*X) (hx4 : 4*X ≤ 3*P+2)
    (hX : X=x-P*C) (ht : 4*x < 3*P^3)
    (hsm : |x-P^2*X| < P^2) (hbg : P^2 < 2*|x-P^2*X|)
    (hs : 2*(C-P*X)^2=2*X^2+(P^2-1)) (hw : CBlock (6*h) (x^2)) : False := by
  let R := P/2
  let M := R+P*R
  have hr : 2*R+1=P := by unfold R; omega
  have hm : 2*M=P^2-1 := by unfold M; nlinarith only [hr,congrArg (P*·) hr]
  have hp' : (3:ℤ)^(2*h)=P^2 := by rw [hp,Nat.mul_comm,pow_mul]
  rw [show 6*h=2*h+(2*h+2*h) by omega] at hw
  obtain ⟨f,t,hf,hf',hxx⟩ := cubic_cut hw
  obtain ⟨g,j,hg,hj,ht'⟩ := cubic_cut hf'
  rw [ht',hp'] at hxx
  have hbound {a : ℤ} (ha : CBlock (2*h) a) : 0 ≤ a ∧ a ≤ M := by
    have := cubic_size ha
    rw [hp'] at this
    omega
  have hfb := hbound hf
  have hgb := hbound hg
  have hjb := hbound hj
  rw [two_mul] at hf hg hj
  obtain ⟨F,W,hF,hW,ef⟩ := cubic_cut hf
  obtain ⟨U,B,hU,hB,eg⟩ := cubic_cut hg
  obtain ⟨J,Z,hJ,hZ,ej⟩ := cubic_cut hj
  rw [← hp] at ef eg ej
  have hbound' {a : ℤ} (ha : CBlock h a) : 0 ≤ a ∧ a ≤ R := by
    have := cubic_size ha
    rw [← hp] at this
    omega
  have hFb := hbound' hF
  have hUb := hbound' hU
  have hJb := hbound' hJ
  have hZb := hbound' hZ
  let H := W+P*(g+P^2*j)-2*C*X-P*C^2
  have hX' : X^2=F+P*H := by
    unfold H
    rw [show x=X+P*C by linarith only [hX],ef] at hxx
    linear_combination hxx
  have hH3 : H%3=W%3 := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    unfold H
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hp3
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hx3
    exact ⟨a*(g+P^2*j)-2*C*b-a*C^2,by rw [hb,ha]; ring⟩
  have he : 0 ≤ f+P^2*g ∧ 2*(f+P^2*g) < P^4 := by
    constructor
    · exact add_nonneg hfb.1 (mul_nonneg (sq_nonneg P) hgb.1)
    · nlinarith only [hfb.2,hm,mul_le_mul_of_nonneg_left (by omega : 2*g ≤ P^2-1) (sq_nonneg P)]
  have hxx' : x^2=P^4*(J+P*Z)+(f+P^2*g) := by rw [hxx,ej]; ring
  obtain ⟨hd,hn⟩ := cubic_close hp9 hx hx4 ht hsm hbg (by omega : 0 ≤ F ∧ 2*F < P)
    (by omega : 0 ≤ J ∧ 2*J < P) he hX' hxx'
  have hhr : H ≤ R := by
    have := (cubic_size hW).2.2
    omega
  have hx2 : 0 < X^2 ∧ X^2 ≤ M := by
    refine ⟨by positivity,?_⟩
    unfold M
    exact hX'.le.trans (add_le_add hFb.2 (mul_le_mul_of_nonneg_left hhr (by omega)))
  have heq : x^2+M=(P^2+1)*C^2+P^2*X^2 := by
    rw [show x=X+P*C by linarith only [hX]]
    nlinarith only [hm,hs]
  obtain ⟨hc,c,hc',hu,hb⟩ := cubic_join hp9 hr hm hfb hgb hjb hFb hUb hJb hx2 hX' ef eg ej hxx heq
  obtain ⟨hwz,hc0⟩ := cubic_high hp hp3 hr hW hB hZ hH3 hd hFb.1 hJb.1 hUb.2 hc' hu hn hb
  obtain ⟨m,l,hmp,hl,hl3,hn4⟩ := cubic_power hx hx3
  have hN : (3:ℤ)^(2*m)*l^2=F+P*H := by
    rw [← hX',hl,mul_pow,← pow_mul,Nat.mul_comm m 2]
  have hn1 : 1 < (3:ℤ)^(2*m) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨hmh,hcd⟩ := cubic_residue hp hp9 hr rfl hn1 hn4 hl3 hN hF hU hJ hu hc0 (hc hwz) (cubic_even hp2 hs)
  exact cubic_finish hp hp9 hx hx' (by omega) hs hmp hmh rfl ⟨l,hl⟩ hcd

theorem cubic_no_return {a Q x y F : ℕ} (ha : 0 < a)
    (hs : (3^(3*a))^2=2*Q+1) (hx : x^2 < Q) (hx0 : 2*Q < 3*x^2)
    (hy : y^2=x^2+Q)
    (hav : ∀ i < 6*a, 3*((3^i*x^2)%Q) < Q ∨ 2*Q ≤ 3*((3^i*x^2)%Q))
    (hF : F=3^(3*a)*x+y ∨ F+y=3^(3*a)*x) :
    ¬2*Q ∣ (3^(2*a)-1)*F := by
  have hq : 0 < Q := by omega
  have hx' : 0 < x := by by_contra! h; rw [show x=0 by omega] at hx0; omega
  have hy' : 0 < y := by by_contra! h; rw [show y=0 by omega] at hy; omega
  have hl : 3^(6*a)=2*Q+1 := by rw [show 6*a=3*a*2 by omega,pow_mul,hs]
  have hx3 := (low_digits (show 0 < 6*a by omega) (x:=x) (y:=y) (by omega)).1
  obtain ⟨w,hw,hd,he⟩ := avoids_read hx hav
  have heq : x^2=Nat.ofDigits 3 w := by
    have hrem : (3^(6*a)*x^2)%Q=x^2 := remainder (b:=x^2) hx (by rw [hl]; ring)
    rw [hrem,hl,add_mul,one_mul] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*Q) (by omega)
  have hword := cubic_read hd
  rw [hw,← heq,Nat.cast_pow] at hword
  let P : ℕ := 3^a
  have hp : 3 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hp3 : (P:ℤ)%3=0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast (dvd_pow_self 3 ha.ne'))
  have hpo : (P:ℤ)%2=1 := by
    have : P%2=1 := by unfold P; rw [Nat.pow_mod]; simp
    omega
  have ht : 3^(3*a)=P^3 := by unfold P; rw [Nat.mul_comm,pow_mul]
  have hm : 2*Q=(3^(2*a)-1)*(P^4+P^2+1) := by
    rw [show 2*a=a*2 by omega,pow_mul,show 3^a=P by rfl]
    rw [ht] at hs
    have he' : (P^2-1+1)*(P^4+P^2+1)=P^2*(P^4+P^2+1) := by
      rw [Nat.sub_add_cancel (by nlinarith : 1 ≤ P^2)]
    rw [add_mul,one_mul] at he'
    nlinarith only [he',hs]
  intro h
  rw [hm] at h
  obtain ⟨C,hC⟩ := Nat.dvd_of_mul_dvd_mul_left
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : 2*a ≠ 0) (by decide : 1 < 3))) h
  rw [hC,ht] at hF
  rw [ht] at hs
  have hc : ((P:ℤ)^4+P^2+1)*C=(P:ℤ)^3*x+y ∨ ((P:ℤ)^4+P^2+1)*C=(P:ℤ)^3*x-y := by
    rcases hF with h|h
    · left; exact_mod_cast h
    · right; apply eq_sub_of_add_eq; exact_mod_cast h
  have he' : ((P:ℤ)^3)^2=2*(Q:ℤ)+1 := by exact_mod_cast hs
  have hlo : ((P:ℤ)^3)^2-1 < 3*(x:ℤ)^2 := by rw [he',add_sub_cancel_right]; exact_mod_cast hx0
  have hhi : 2*(x:ℤ)^2 < ((P:ℤ)^3)^2-1 := by
    rw [he',add_sub_cancel_right]; exact_mod_cast (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2))
  have he2 : 2*(y:ℤ)^2=2*(x:ℤ)^2+((P:ℤ)^3)^2-1 := by
    rw [he',show (y:ℤ)^2=(x:ℤ)^2+Q by exact_mod_cast hy]; ring
  let X : ℤ := x-(P:ℤ)*C
  obtain ⟨hbg,hsm,hsc,hx4,hx2⟩ := cubic_scale (by omega : (3:ℤ) ≤ P) rfl rfl rfl
    (by omega : (0:ℤ) < x) (by omega : (0:ℤ) < y) hlo hhi he2 hc (rfl : X=_)
  obtain ⟨hp9,hX,hX3,hlow,hup⟩ := cubic_bounds (by omega : (3:ℤ) ≤ P) hp3 hpo
    (by omega : (x:ℤ)%3=0) rfl (rfl : X=_) hsm hsc hx2 hhi
  exact cubic_blocks (by simp [P] : (P:ℤ)=3^a) hp9 hpo hp3
    hX hX3 hlow hup rfl hx4 hsm hbg hsc hword

private theorem signed_root_bounds {T Q x y : ℕ}
    (hs : T^2=2*Q+1) (hx : x^2 < Q) (hx0 : 2*Q < 3*x^2)
    (hy : y^2=x^2+Q) (h3 : 3 ∣ x) : x < y ∧ y < T ∧ T+1 < y+x := by
  have hx' : 0 < x := by by_contra! h; rw [show x=0 by omega] at hx0; omega
  have hx3 := Nat.le_of_dvd hx' h3
  have ht5 : 5 ≤ T := by nlinarith
  have hyx : x < y := by nlinarith
  have hyt : y < T := by nlinarith
  have h1 : T < 2*x := by nlinarith
  have h2 : 3*T < 4*y := by nlinarith
  exact ⟨hyx,hyt,by omega⟩

private theorem signed_half_gap {T Q x y F : ℕ}
    (hs : T^2=2*Q+1) (hx : x^2 < Q) (hx0 : 2*Q < 3*x^2)
    (hy : y^2=x^2+Q) (h3 : 3 ∣ x)
    (hf : F=T*x+y ∨ F+y=T*x) : ¬2*Q ∣ (T-1)*F := by
  obtain ⟨hyx,hyt,hsum⟩ := signed_root_bounds hs hx hx0 hy h3
  have hm : 2*Q=(T-1)*(T+1) := by
    rw [Nat.sub_mul,one_mul,show T*(T+1)=2*Q+1+T by nlinarith]; omega
  intro h
  rw [hm] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < T-1) h
  rcases hf with hf|hf
  · have he : F=y-x+(T+1)*x := by rw [hf,add_mul,one_mul]; omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hd)
    omega
  · have he : (T+1)*x=F+(y+x) := by rw [add_mul,one_mul]; omega
    have hh : T+1 ∣ F+(y+x) := he ▸ dvd_mul_right _ _
    obtain ⟨k,hk⟩ := (Nat.dvd_add_iff_right hd).mpr hh
    rcases (show k ≤ 1 ∨ 2 ≤ k by omega) with h|h
    · have := Nat.mul_le_mul_left (T+1) h; omega
    · have := Nat.mul_le_mul_left (T+1) h; omega

private theorem signed_index {n Q F : ℕ}
    (hn : 0 < n)
    (hhalf : ¬2*Q ∣ (3^n-1)*F)
    (hthree : ∀ a, 0 < a → n=3*a → ¬2*Q ∣ (3^(2*a)-1)*F)
    (hsmall : ∀ m, 2 ≤ m → 2*m+1 ≤ n → ¬2*Q ∣ (3^m-1)*F)
    {r : ℕ} (hr : r ∣ 2*n) (hd : 2*Q ∣ (3^r-1)*F) : r=2*n := by
  have hn' : ¬r ∣ n := fun h => hhalf (dvd_trans hd
    (Nat.mul_dvd_mul (Nat.pow_sub_one_dvd_pow_sub_one 3 h) (dvd_refl F)))
  have hr0 := Nat.pos_of_dvd_of_pos hr (by omega)
  obtain ⟨b,hb⟩ := hr
  have hodd : ¬2 ∣ b := by
    rintro ⟨l,hl⟩
    rw [hl,mul_left_comm] at hb
    exact hn' ⟨l,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hb⟩
  have hr2 : 2 ∣ r := (Nat.prime_two.dvd_mul.mp (by rw [← hb]; exact dvd_mul_right _ _)).resolve_right hodd
  rcases (show b=1 ∨ b=3 ∨ 5 ≤ b by omega) with h|h|h
  · rw [h] at hb; omega
  · obtain ⟨a,ha⟩ := hr2
    rw [h] at hb
    exact False.elim (hthree a (by omega) (by omega) (by rwa [← ha]))
  · have := Nat.mul_le_mul_left r h
    exact False.elim (hsmall r (by omega) (by omega) hd)

noncomputable def SignedPeriod (Q F : ℕ) : ℕ := orderOf (3 : ZMod (2*Q / Nat.gcd (2*Q) F))

theorem signed_period_iff {Q F m : ℕ} (hq : 0 < Q) :
    SignedPeriod Q F ∣ m ↔ 2*Q ∣ (3^m-1)*F := by
  let c := Nat.gcd (2*Q) F
  let z := 2*Q/c
  let t := F/c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left F (by omega)
  have hz : c*z=2*Q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht : c*t=F := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hco : z.Coprime t := Nat.coprime_div_gcd_div_gcd hc
  have hret : SignedPeriod Q F ∣ m ↔ z ∣ 3^m-1 :=
    (period_dvd_iff z m).trans ⟨fun h => (Nat.modEq_iff_dvd' (Nat.one_le_pow m 3 (by decide))).mp h.symm,
      fun h => ((Nat.modEq_iff_dvd' (Nat.one_le_pow m 3 (by decide))).mpr h).symm⟩
  rw [hret]
  constructor
  · intro hd
    rw [← hz,← ht,mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _)
  · intro hd
    rw [← hz,← ht,mul_left_comm] at hd
    exact hco.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hc hd)

theorem signed_root_period {n Q x y F : ℕ} (hn : 0 < n)
    (hs : (3^n)^2=2*Q+1)
    (hx : x^2 < Q) (hx0 : 2*Q < 3*x^2) (hy : y^2=x^2+Q)
    (hav : ∀ i < 2*n, 3*((3^i*x^2)%Q) < Q ∨ 2*Q ≤ 3*((3^i*x^2)%Q))
    (hF : F=3^n*x+y ∨ F+y=3^n*x) : SignedPeriod Q F=2*n := by
  have hl : 3^(2*n)=2*Q+1 := by rw [mul_comm 2 n,pow_mul,hs]
  have h3x := (low_digits (by omega : 0 < 2*n)
    (by rw [hl,hy];ring : 2*y^2+1=2*x^2+3^(2*n))).1
  have hq : 0 < Q := by omega
  have hper := signed_period_iff (F:=F) hq (m:=2*n)
  have hd : SignedPeriod Q F ∣ 2*n := by
    rw [hper,hl,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  refine signed_index hn (signed_half_gap hs hx hx0 hy h3x hF) ?_ (fun _ hm hkm => end_no_return hm hkm hs hx hx0 hy hav hF) hd
    ((signed_period_iff hq).mp (dvd_refl _))
  intro a ha he
  rw [he] at hs hF hav
  rw [show 2*(3*a)=6*a by omega] at hav
  exact cubic_no_return ha hs hx hx0 hy hav hF

def SignedFull (u v q g n : ℕ) : Prop :=
  ∀ F : ℕ, F=3^n*(g*u)+g*v ∨ F+g*v=3^n*(g*u) → SignedPeriod (g^2*q) F=2*n

theorem candidate_signed_full {u v q g n : ℕ} (hs : RootShape u v q g)
    (hav : ∀ i < orderOf (3 : ZMod q), 3*((3^i*u^2)%q) < q ∨ 2*q ≤ 3*((3^i*u^2)%q))
    (hn : n*2=orderOf (3 : ZMod q)) : SignedFull u v q g n := by
  obtain ⟨hu,hc,he,hg,hl,hh,heq⟩ := hs
  have hL := period_pos ⟨hu,hc,he,hg,hl,hh,heq,hav⟩
  have hT : (3^n)^2=2*(g^2*q)+1 := by rw [← pow_mul,hn,heq]; ring
  intro F hF
  refine signed_root_period (by omega : 0 < n) hT ?_ ?_ ?_ ?_ hF
  · rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_left hh (by positivity)
  · rw [mul_pow,mul_left_comm 2,mul_left_comm 3]
    exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  · rw [mul_pow,mul_pow,he,mul_add]
  · intro i hi
    rw [mul_pow,mul_left_comm (3^i) (g^2),Nat.mul_mod_mul_left,
      mul_left_comm 3 (g^2),mul_left_comm 2 (g^2)]
    rcases hav i (by omega) with h1|h1
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left h1 (by positivity))
    · exact Or.inr (Nat.mul_le_mul_left _ h1)

private theorem arc_order (q j : ℕ) : orderOf (3 : ZMod q) ∣ j ↔ q ∣ 3^j-1 := by
  rw [period_dvd_iff]
  have h := Nat.modEq_iff_dvd' (n:=q) (Nat.one_le_pow j 3 (by decide))
  exact ⟨fun t => h.mp t.symm,fun t => (h.mpr t).symm⟩

private theorem norm_rect {A B d e : ℕ} (hA : 0<A) (hB : 0<B)
    (hd : 0<d) (_he : 0<e) (h : A*B=d*e) :
    ∃ a b c f : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<f ∧
      A=a*c ∧ B=b*f ∧ d=a*f ∧ e=b*c := by
  obtain ⟨a,f,ha,hf,haf⟩ := Nat.dvd_mul.mp (by rw [h];exact dvd_mul_right _ _ : d ∣ A*B)
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨b,hb⟩ := hf
  rw [mul_comm f b] at hb
  subst B d
  have ha0 := Nat.pos_of_mul_pos_right hA
  have hf0 := Nat.pos_of_mul_pos_left hB
  refine ⟨a,b,c,f,ha0,Nat.pos_of_mul_pos_right hB,Nat.pos_of_mul_pos_left hA,
    hf0,rfl,rfl,rfl,?_⟩
  exact Nat.eq_of_mul_eq_mul_left hd (by rw [← h];ring)

private theorem norm_two_sides {x y T : ℕ} (ht : 11<T)
    (ho : T%4=1 ∨ T%4=3) (hxy : x<y) (hs : T^2+2*x^2=2*y^2+1) :
    ∃ a b c f : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<f ∧
      T=a*c+2*(b*f) ∧ (a*c=2*(b*f)+1 ∨ 2*(b*f)=a*c+1) ∧
      y=x+2*(a*f) ∧ y+x=2*(b*c) := by
  obtain ⟨A,B,hA,hB,hT,hsgn⟩ :
      ∃ A B : ℕ, 0<A ∧ 0<B ∧ T=A+2*B ∧ (A=2*B+1 ∨ 2*B=A+1) := by
    rcases ho with h|h
    · exact ⟨T/2+1,T/4,by omega,by omega,by omega,.inl (by omega)⟩
    · exact ⟨T/2,T/4+1,by omega,by omega,by omega,.inr (by omega)⟩
  have h0 : T^2=8*(A*B)+1 := by
    rw [hT]
    rcases hsgn with h|h
    · rw [h];ring
    · rw [h];nlinarith only [congrArg (fun i : ℕ => i*A) h]
  have hp : (y-x)*(y+x)=4*(A*B) := by
    have h1 := Nat.sub_add_cancel hxy.le
    nlinarith only [h0,hs,congrArg (fun j : ℕ => j*(y+x)) h1]
  have hpar : 2 ∣ y+x := by
    by_contra h
    have h1 : ¬2 ∣ y-x := by omega
    have h2 : 2 ∣ (y-x)*(y+x) := by rw [hp];omega
    exact (Nat.prime_two.dvd_mul.mp h2).elim h1 h
  obtain ⟨d,hd⟩ : 2 ∣ y-x := by omega
  obtain ⟨e,he⟩ := hpar
  rw [hd,he] at hp
  obtain ⟨a,b,c,f,ha,hb,hc,hf,hac,hbf,haf,hbc⟩ :=
    norm_rect hA hB (by omega : 0<d) (by omega : 0<e) (by nlinarith only [hp])
  exact ⟨a,b,c,f,ha,hb,hc,hf,by rw [← hac,← hbf,hT],
    by rw [← hac,← hbf];exact hsgn,by omega,by omega⟩

private theorem norm_coprime {a b c f : ℕ}
    (hs : a*c=2*(b*f)+1 ∨ 2*(b*f)=a*c+1) :
    ¬2 ∣ a ∧ a.Coprime b ∧ (a^2+2*b^2).Coprime (4*a*b) := by
  have h2 : ¬2 ∣ a := by
    intro h
    have := dvd_mul_of_dvd_left h c
    omega
  have hc : a.Coprime b := by
    have h1 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) c
    have h2' := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) f) 2
    apply Nat.dvd_one.mp
    rcases hs with h|h
    · rw [h] at h1;exact (Nat.dvd_add_iff_right h2').mpr h1
    · rw [h] at h2';exact (Nat.dvd_add_iff_right h1).mpr h2'
  have h2a := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have h2m : (a^2+2*b^2).Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    exact h2 (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ a^2))
  have hma : (a^2+2*b^2).Coprime a := by
    apply Nat.coprime_of_dvd'
    intro p _ hp ha
    have h1 := (Nat.dvd_add_iff_right (dvd_pow ha (by decide : (2:ℕ)≠0))).mpr hp
    have h3 := Nat.dvd_gcd ha h1
    rwa [(h2a.symm.mul_right (hc.pow_right 2)).gcd_eq_one] at h3
  have hmb : (a^2+2*b^2).Coprime b := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hb
    have h1 := (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_pow hb (by decide : (2:ℕ)≠0)) 2)).mpr hp
    have h3 := Nat.dvd_gcd h1 hb
    rwa [(hc.pow_left 2).gcd_eq_one] at h3
  exact ⟨h2,hc,((h2m.pow_right 2).mul_right hma).mul_right hmb⟩
private theorem norm_algebra {T x y a b c f : ℕ} (hT : T=a*c+2*(b*f))
    (hs : a*c=2*(b*f)+1 ∨ 2*(b*f)=a*c+1) (hy : y=x+2*(a*f))
    (hx : y+x=2*(b*c)) :
    T^2=8*(a*b*c*f)+1 ∧ (a^2+2*b^2)*(c^2+2*f^2)=1+2*y^2 ∧
    ((T*y=2*(c*f)*(a^2+2*b^2)+x ∧ T*y+x=2*(a*b)*(c^2+2*f^2)) ∨
     (T*y=2*(a*b)*(c^2+2*f^2)+x ∧ T*y+x=2*(c*f)*(a^2+2*b^2))) := by
  have hu : b*c=a*f+x := by omega
  have hv : y=a*f+b*c := by omega
  have h1 : (a*c)^2+(2*(b*f))^2=1+4*(a*b*c*f) := by
    rcases hs with h|h
    · nlinarith only [congrArg (fun i : ℕ => i^2) h,congrArg (fun i : ℕ => i*(b*f)) h]
    · nlinarith only [congrArg (fun i : ℕ => i^2) h,congrArg (fun i : ℕ => i*(a*c)) h]
  rw [hT,hv]
  refine ⟨by linear_combination h1,by linear_combination h1,?_⟩
  have h2 := congrArg (fun i : ℕ => (a*c)*i) hu
  have h3 := congrArg (fun i : ℕ => (2*(b*f))*i) hu
  rcases hs with h|h
  · left
    constructor <;> nlinarith only [h2,h3,congrArg (fun i : ℕ => i*x) h]
  · right
    constructor <;> nlinarith only [h2,h3,congrArg (fun i : ℕ => i*x) h]

private theorem norm_raw {T x y S : ℕ} (hT : 11<T) (ho : T%4=1 ∨ T%4=3)
    (hx : x<y) (he : T^2+2*x^2=2*y^2+1) (hS : T^2=S+1) :
    ∃ a b c f : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<f ∧
      T=a*c+2*(b*f) ∧ (a*c=2*(b*f)+1 ∨ 2*(b*f)=a*c+1) ∧
      ((y=x+2*(a*f) ∧ y+x=2*(b*c)) ∨ (y=x+2*(b*c) ∧ y+x=2*(a*f))) ∧
      (a^2+2*b^2)*(c^2+2*f^2)=1+2*y^2 ∧
      4*a*b*(T*y-x)=S*(a^2+2*b^2) ∧ 4*c*f*(T*y+x)=S*(c^2+2*f^2) := by
  obtain ⟨a,b,c,f,ha,hb,hc,hf,ht,hs,hy,hx'⟩ := norm_two_sides hT ho hx he
  obtain ⟨h1,h2,h3⟩ := norm_algebra ht hs hy hx'
  have h4 : S=8*(a*b*c*f) := by omega
  rcases h3 with h|h
  · refine ⟨a,b,c,f,ha,hb,hc,hf,ht,hs,.inl ⟨hy,hx'⟩,h2,?_,?_⟩
    · rw [h.1,Nat.add_sub_cancel,h4];ring
    · rw [h.2,h4];ring
  · refine ⟨c,f,a,b,hc,hf,ha,hb,?_,?_,.inr ⟨by rw [hy,mul_comm a],by rw [hx',mul_comm b]⟩,?_,?_,?_⟩
    · rw [mul_comm c,mul_comm f];exact ht
    · rw [mul_comm c,mul_comm f];exact hs
    · rw [mul_comm];exact h2
    · rw [h.1,Nat.add_sub_cancel,h4];ring
    · rw [h.2,h4];ring

private theorem norm_large {T S x y h : ℕ} (ht : T=3^h) (hT : T^2=S+1)
    (hx : 0<x) (hxy : x<y) (h1 : 2*x^2<S) (h2 : S<3*x^2)
    (he : S+2*x^2=2*y^2) :
    27≤T ∧ 7*S<8*(T*y-x) ∧ T*y+x<S := by
  have h3 : 6*y^2>5*S := by omega
  have h4 : y<T := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h5 := Nat.pow_le_pow_left (show y+1 ≤ T by omega) 2
  have h6 : 11<T := by
    have h7 : y≤T-1 := by omega
    have h8 : T-1+1=T := by omega
    have h9 := Nat.pow_le_pow_left h7 2
    nlinarith only [h3,hT,h4,hxy,hx,h9,congrArg (fun z : ℕ => z^2) h8,h8]
  have ht3 : 3≤h := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : h≤2)
    norm_num at this
    omega
  have h27 : 27≤T := by rw [ht];exact Nat.pow_le_pow_right (by decide : 0<3) ht3
  have hy : T*y+x<S := by
    have := Nat.mul_le_mul_left T (by omega : y+1≤T)
    nlinarith only [this,hT,hxy,h4]
  have hs : 728≤S := by nlinarith only [hT,h27]
  have hsmall : 100*x<3*S := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2,h1,hs]
  have hbig : 91*S<100*(T*y) := by
    by_contra! h
    have h9 := Nat.mul_lt_mul_of_pos_left h3 (by omega : 0<S)
    have h10 := Nat.mul_le_mul_right (y^2) (by omega : S≤T^2)
    nlinarith only [Nat.pow_le_pow_left h 2,h9,h10]
  exact ⟨h27,by omega,hy⟩

def MirrorDigits (L X : ℕ) : Prop := ∀ t : ℕ, t ≤ L → 2*(X%3^t) < 3^t
theorem mirror_word {L X : ℕ} (hx : X < 3^L) :
    MirrorDigits L X ↔ ∃ w : List ℕ, w.length=L ∧ (∀ d ∈ w, d ≤ 1) ∧ Nat.ofDigits 3 w=X := by
  constructor
  · intro hd
    induction L generalizing X with
    | zero =>
      rw [pow_zero] at hx
      exact ⟨[],rfl,by simp,by simp;omega⟩
    | succ L ih =>
      have h0 := hd _ (le_refl _)
      rw [Nat.mod_eq_of_lt hx,pow_succ'] at h0
      have h1 : X/3^L ≤ 1 := by
        by_contra! h
        have := Nat.mul_le_mul_left (3^L) (show 2 ≤ X/3^L by omega)
        nlinarith only [h0,this,Nat.mul_div_le X (3^L),Nat.zero_le ((3:ℕ)^L)]
      obtain ⟨w,hl,hw,hv⟩ := ih (Nat.mod_lt X (by positivity)) (by
        intro t ht
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ ht)]
        exact hd _ (by omega))
      refine ⟨w++[X/3^L],by simp [hl],?_,?_⟩
      · intro d h
        rcases List.mem_append.mp h with h|h
        · exact hw _ h
        · rwa [List.mem_singleton.mp h]
      · rw [Nat.ofDigits_append,hl,hv,Nat.ofDigits_cons,Nat.ofDigits_nil,mul_zero,add_zero]
        exact Nat.mod_add_div _ _
  · rintro ⟨w,hl,hw,rfl⟩ t ht
    have h1 : (w.take t).length=t := by rw [List.length_take,hl,min_eq_left ht]
    have h2 := binary_bound (w.take t) (fun d hd => hw d (List.mem_of_mem_take hd))
    rw [h1] at h2
    have h3 := congrArg (Nat.ofDigits 3) (List.take_append_drop t w)
    rw [Nat.ofDigits_append,h1] at h3
    rw [← h3,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega

theorem mirror_read {X L Q : ℕ} (hx : X < Q) (hl : 3^L=2*Q+1) :
    MirrorDigits L X ↔ ∀ i < L, 3*((3^i*X)%Q) < Q ∨ 2*Q ≤ 3*((3^i*X)%Q) := by
  have hQ : 0 < Q := by omega
  have he : 3^L*X=2*Q*X+X := by rw [hl];ring
  have hr : 3^L*X%Q=X := by
    rw [he,show 2*Q*X+X=X+Q*(2*X) by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  rw [mirror_word (show X < 3^L by omega)]
  constructor
  · rintro ⟨w,hw,hd,hv⟩
    exact read_avoids (w:=w) hQ ⟨hw,hd,by rw [hv,hr,he]⟩
  · intro h
    obtain ⟨w,hw,hd,hv⟩ := avoids_read hx h
    rw [hr,he] at hv
    exact ⟨w,hw,hd,Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*Q) (by omega)⟩

theorem mirror_root_digits {u v q g L : ℕ} (hs : RootShape u v q g)
    (hl : L=orderOf (3 : ZMod q)) :
    MirrorDigits L ((g*u)^2) ↔ ∀ i < L, 3*((3^i*u^2)%q) < q ∨ 2*q ≤ 3*((3^i*u^2)%q) := by
  obtain ⟨_,_,_,hg,_,h1,h2⟩ := hs
  have h3 : 0 < g^2 := by positivity
  have h4 : (g*u)^2 < g^2*q := by rw [mul_pow];exact Nat.mul_lt_mul_of_pos_left h1 h3
  rw [mirror_read h4 (by rw [hl,h2];ring)]
  simp only [mul_pow,mul_left_comm (3^_) (g^2),Nat.mul_mod_mul_left,
    mul_left_comm 3 (g^2),mul_left_comm 2 (g^2),Nat.mul_lt_mul_left h3,Nat.mul_le_mul_left_iff h3]

def CoverHit (u v q g : ℕ) : Prop :=
  RootShape u v q g ∧
    ∀ i < orderOf (3 : ZMod q), 3*((3^i*u^2)%q) < q ∨ 2*q ≤ 3*((3^i*u^2)%q)

theorem cover_data {u v q g : ℕ} (h : CoverHit u v q g) :
    0 < u ∧ Nat.Coprime u v ∧ v^2 = u^2+q ∧ 0 < g ∧ 2*q < 3*u^2 ∧
    u^2 < q ∧ 3^(orderOf (3 : ZMod q)) = 2*q*g^2+1 ∧
    ∀ i < orderOf (3 : ZMod q), 3*((3^i*u^2)%q) < q ∨ 2*q ≤ 3*((3^i*u^2)%q) := by
  obtain ⟨⟨hu,hc,hv,hg,hl,hm,he⟩,ha⟩ := h
  exact ⟨hu,hc,hv,hg,hl,hm,he,ha⟩


/-- The normalized denominator and numerator of one signed central fraction. -/
def RSFDen (S V : ℕ) : ℕ := S / Nat.gcd S V

def RSFNum (S V : ℕ) : ℕ := V / Nat.gcd S V

theorem rsf_reduce {S V : ℕ} (hs : 0< S) :
    0< RSFDen S V ∧ Nat.Coprime (RSFNum S V) (RSFDen S V) ∧
    Nat.gcd S V*RSFDen S V=S ∧ Nat.gcd S V*RSFNum S V=V ∧
    S/RSFDen S V=Nat.gcd S V := by
  have hd : Nat.gcd S V ∣ S := Nat.gcd_dvd_left _ _
  have hf : 0< RSFDen S V := Nat.div_pos (Nat.le_of_dvd hs hd) (Nat.gcd_pos_of_pos_left _ hs)
  have he : Nat.gcd S V*RSFDen S V=S := Nat.mul_div_cancel' hd
  exact ⟨hf,(Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hs)).symm,he,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),by
      conv_lhs => lhs;rw [←he]
      exact Nat.mul_div_cancel _ hf⟩

theorem rsf_same {S U H V W : ℕ} (hS : 0< S) (hH : 0< H)
    (hc : U.Coprime H) (h : H*W=S*U) (he : Nat.gcd S V=Nat.gcd S W) :
    RSFDen S V=H := by
  unfold RSFDen
  rw [he]
  have ht : H ∣ S := hc.symm.dvd_of_dvd_mul_right (by rw [←h];exact dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := ht
  have hw : W=r*U := Nat.eq_of_mul_eq_mul_left hH (by rw [h,hr,mul_assoc])
  rw [hr,hw,mul_comm H,Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]
  exact Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_left (hr ▸ hS : 0< H*r))

theorem rsf_gcd_step {S T V W x : ℕ} (h : T*V=S*x+W ∨ T*V+W=S*x) :
    Nat.gcd S V ∣ W := by
  have h1 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left S V) x
  have h2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right S V) T
  rcases h with h|h
  · exact (Nat.dvd_add_iff_right h1).mpr (h ▸ h2)
  exact (Nat.dvd_add_iff_right h2).mpr (h.symm ▸ h1)

theorem rsf_swap {S T V W x y : ℕ} (ht : T^2=S+1)
    (h : V=T*x+y ∧ W=T*y+x ∨ V+y=T*x ∧ W+x=T*y) :
    (T*V=S*x+W ∨ T*V+W=S*x) ∧ Nat.gcd S V=Nat.gcd S W := by
  have ⟨h1,h2⟩ : (T*V=S*x+W ∨ T*V+W=S*x) ∧ (T*W=S*y+V ∨ T*W+V=S*y) := by
    rcases h with ⟨hv,hw⟩|⟨hv,hw⟩
    · rw [hv,hw]
      exact ⟨.inl (by nlinarith only [congrArg (fun i : ℕ => i*x) ht]),
        .inl (by nlinarith only [congrArg (fun i : ℕ => i*y) ht])⟩
    exact ⟨.inr (by nlinarith only [congrArg (fun i : ℕ => i*x) ht,hw,congrArg (T*·) hv]),
      .inr (by nlinarith only [congrArg (fun i : ℕ => i*y) ht,hv,congrArg (T*·) hw])⟩
  exact ⟨h1,Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (rsf_gcd_step h1))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (rsf_gcd_step h2))⟩

theorem rsf_error {S T V W x : ℕ} (hs : 0< S) (hx : x< T) (hw : W< S)
    (h : T*V=S*x+W ∨ T*V+W=S*x) :
    let F := RSFDen S V
    let K := RSFNum S V
    K^2*T^2≤ x^2*F^2+4*T*F^2 ∧ x^2*F^2≤ K^2*T^2+4*T*F^2 := by
  dsimp only
  let F := RSFDen S V
  let K := RSFNum S V
  let D := Nat.gcd S V
  obtain ⟨_,_,h1,h2,_⟩ := rsf_reduce (V:=V) hs
  have hd : 0< D := Nat.gcd_pos_of_pos_left _ hs
  have h3 : T*K≤ x*F+F ∧ x*F≤ T*K+F := by
    have ha : D*(T*K)=T*V := by unfold D K;rw [mul_left_comm,h2]
    have hb : D*(x*F)=S*x := by unfold D F;rw [mul_left_comm,h1,mul_comm]
    constructor <;> apply le_of_mul_le_mul_left _ hd <;> rw [mul_add,ha,hb] <;>
      change D*F=S at h1 <;> omega
  obtain ⟨h4,h5⟩ := h3
  have h6 : x*F+F≤ T*F := by nlinarith only [Nat.mul_le_mul_right F hx]
  have h8 : F^2≤ T*F^2 := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · nlinarith only [Nat.pow_le_pow_left h4 2,Nat.mul_le_mul_right F h6,h8]
  nlinarith only [Nat.pow_le_pow_left h5 2,Nat.mul_le_mul_right F (h4.trans h6),h8]

theorem rsf_common {S T V W x y : ℕ} (hs : 0< S) (ht : T^2=S+1)
    (hy : 2*y^2=S+2*x^2) (hle : y≤ T*x)
    (h : V=T*x+y ∧ W=T*y+x ∨ V+y=T*x ∧ W+x=T*y) :
    Nat.gcd (RSFDen S V) (S/RSFDen S V) ∣ 4*Nat.gcd x y := by
  let D := Nat.gcd S V
  let F := RSFDen S V
  let E := Nat.gcd F (S/F)
  obtain ⟨_,hc,hf,hk,hd⟩ := rsf_reduce (V:=V) hs
  have hg := (rsf_swap ht h).2
  have he : E ∣ D := by unfold D;rw [← hd];exact Nat.gcd_dvd_right F (S/F)
  have hv : E ∣ V := dvd_trans he (Nat.gcd_dvd_right _ _)
  have hw : E ∣ W := dvd_trans he (by unfold D;rw [hg];exact Nat.gcd_dvd_right S W)
  obtain ⟨Z,hz,hv'⟩ : ∃ Z : ℕ, (V=Z+2*y ∨ Z=V+2*y) ∧ V*Z+y^2=(T*x)^2 := by
    rcases h with ⟨h,_⟩|⟨h,_⟩
    · have h0 := Nat.sub_add_cancel hle
      refine ⟨T*x-y,.inl (by omega),?_⟩
      rw [h]
      nlinarith only [congrArg (fun z : ℕ => z*(T*x+y)) h0]
    refine ⟨T*x+y,.inr (by omega),?_⟩
    nlinarith only [congrArg (fun z : ℕ => z*(T*x+y)) h]
  have hq : S ∣ V*(2*Z) := by
    have ha : V*(2*Z)+S=S*(2*x^2) := by
      nlinarith only [hv',hy,congrArg (fun z : ℕ => z*x^2) ht]
    exact (Nat.dvd_add_iff_left (dvd_refl S)).mpr (by rw [ha]; exact dvd_mul_right _ _)
  have h2 : E ∣ 2*Z := by
    apply dvd_trans (Nat.gcd_dvd_left F (S/F))
    apply hc.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left V hs)
    rw [hf,←mul_assoc,hk]
    exact hq
  have h3 : E ∣ 4*y := by
    have h4 := dvd_mul_of_dvd_right hv 2
    rcases hz with h|h
    · exact (Nat.dvd_add_iff_right h2).mpr (by rw [show 2*Z+4*y=2*V by omega]; exact h4)
    exact (Nat.dvd_add_iff_right h4).mpr (by rw [show 2*V+4*y=2*Z by omega]; exact h2)
  rw [←Nat.gcd_mul_left]
  refine Nat.dvd_gcd ?_ h3
  have h4 : E ∣ 4*(T*y) := by rw [mul_left_comm];exact dvd_mul_of_dvd_right h3 _
  have h5 := dvd_mul_of_dvd_right hw 4
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · rw [h,mul_add] at h5
    exact (Nat.dvd_add_iff_right h4).mpr h5
  rw [←h,mul_add] at h4
  exact (Nat.dvd_add_iff_right h5).mpr h4

theorem rsf_split {S V W a b c f : ℕ} (hs : 0< S)
    (hg : Nat.gcd S V=Nat.gcd S W) (ha : 0< a) (hb : 0< b) (hw : W< S)
    (hr : a*c=2*(b*f)+1 ∨ 2*(b*f)=a*c+1)
    (he : 4*a*b*W=S*(a^2+2*b^2)) :
    RSFDen S V=4*b*a ∧ (4*b).Coprime a ∧ (4*b)^2≤8*RSFDen S V ∧ a^2≤ RSFDen S V := by
  obtain ⟨ho,hc,hm⟩ := norm_coprime hr
  have hF := rsf_same hs (by positivity) hm he hg
  have hn : a^2+2*b^2<4*a*b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    rw [←he,mul_comm S]
    exact Nat.mul_lt_mul_of_pos_left hw (by positivity)
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  rw [hF]
  exact ⟨by ring,(h2.pow_left 2).mul_left hc.symm,by nlinarith only [hn,sq_nonneg a],by omega⟩

structure RSFData (S T x y V : ℕ) : Prop where
  pos : 0< RSFDen S V
  unit : Nat.Coprime (RSFNum S V) (RSFDen S V)
  common : Nat.gcd (RSFDen S V) (S/RSFDen S V) ∣ 4*Nat.gcd x y
  split : ∃ A B : ℕ, RSFDen S V=A*B ∧ A.Coprime B ∧ A^2≤8*RSFDen S V ∧ B^2≤ RSFDen S V
  upper : (RSFNum S V)^2*T^2≤ x^2*(RSFDen S V)^2+4*T*(RSFDen S V)^2
  lower : x^2*(RSFDen S V)^2≤ (RSFNum S V)^2*T^2+4*T*(RSFDen S V)^2

/-- Both signs work for every positive pair satisfying the root inequalities. -/
theorem rsf_data {h T S x y V : ℕ} (hp : T=3^h) (ht : T^2=S+1)
    (hx : 0< x) (h1 : 2*x^2< S) (h2 : S<3*x^2) (hy : 2*y^2=S+2*x^2)
    (hv : V=T*x+y ∨ V+y=T*x) : RSFData S T x y V := by
  have hs : 0< S := by omega
  have hxy : x< y := by nlinarith only [h1,hy,hx]
  have hyt : y< T := by nlinarith only [ht,hy,h1]
  obtain ⟨hT,_,hw⟩ := norm_large hp ht hx hxy h1 h2 hy.symm
  have h4 : T%4=1 ∨ T%4=3 := by
    have h3 : T%2=1 := by rw [hp,Nat.pow_mod];simp
    omega
  obtain ⟨a,b,c,f,ha,hb,hc,hf,_,hr,_,_,hma,hnb⟩ :=
    norm_raw (by omega : 11< T) h4 hxy (by omega) ht
  have hle : y≤ T*x := hyt.le.trans (Nat.le_mul_of_pos_right _ hx)
  have hle' : x≤ T*y := hxy.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨W,hsign⟩ : ∃ W : ℕ, V=T*x+y ∧ W=T*y+x ∨ V+y=T*x ∧ W+x=T*y := by
    rcases hv with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    exact ⟨T*y-x,.inr ⟨h,Nat.sub_add_cancel hle'⟩⟩
  have hw' : W< S := by rcases hsign with h|h <;> omega
  obtain ⟨he,hg⟩ := rsf_swap ht hsign
  obtain ⟨hu,hl⟩ := rsf_error hs (hxy.trans hyt) hw' he
  obtain ⟨hF,hK,_⟩ := rsf_reduce (V:=V) hs
  refine ⟨hF,hK,rsf_common hs ht hy hle hsign,?_,hu,hl⟩
  rcases hsign with ⟨_,hw0⟩|⟨_,hw0⟩
  · have hr' : c*a=2*(f*b)+1 ∨ 2*(f*b)=c*a+1 := by
      rw [mul_comm c,mul_comm f];exact hr
    exact ⟨_,_,rsf_split hs hg hc hf hw' hr' (by rw [hw0];exact hnb)⟩
  exact ⟨_,_,rsf_split hs hg ha hb hw' hr (by rw [show W=T*y-x by omega];exact hma)⟩

section
variable {I : Type} [Fintype I] {Q : ℕ} [NeZero Q]
noncomputable def revSum (X : I → ZMod Q) (t : ZMod Q) : ℂ :=
  ∑ i, ZMod.stdAddChar (t*X i)

end
section
variable {I : Type} [Fintype I] {Q : ℕ} [NeZero Q]

private theorem cb_norm (t : ZMod Q) : ‖ZMod.stdAddChar t‖=1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem cb_one (v : ℂ) (hv : ‖v‖=1) (hi : 0≤v.im) :
    1≤2*v.im+(v*v).re := by
  have h := Complex.normSq_eq_norm_sq v
  rw [hv,Complex.normSq_apply] at h
  have hu := Complex.im_le_norm v
  rw [hv] at hu
  rw [Complex.mul_re]
  nlinarith only [h,mul_nonneg hi (sub_nonneg.mpr hu)]

theorem cube_frequency (X : I → ZMod Q) (z : ℂ) (hz : ‖z‖=1)
    (ha : ∀ i, 0≤(z*ZMod.stdAddChar (X i)).im) :
    (Fintype.card I:ℝ)≤3*‖revSum X 1‖ ∨ (Fintype.card I:ℝ)≤3*‖revSum X 2‖ := by
  have h (i : I) : 1≤2*(z*ZMod.stdAddChar (1*X i)).im+
      (z^2*ZMod.stdAddChar (2*X i)).re := by
    have hj := cb_one _ (show ‖z*ZMod.stdAddChar (X i)‖=1 by rw [norm_mul,hz,cb_norm,one_mul])
      (ha i)
    rw [one_mul,two_mul (X i),AddChar.map_add_eq_mul,
      show z^2*(ZMod.stdAddChar (X i)*ZMod.stdAddChar (X i))=
        z*ZMod.stdAddChar (X i)*(z*ZMod.stdAddChar (X i)) by ring]
    exact hj
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Complex.im_sum,← Complex.re_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at hl
  have h1 := Complex.im_le_norm (z*revSum X 1)
  have h2 := Complex.re_le_norm (z^2*revSum X 2)
  rw [norm_mul,hz,one_mul] at h1
  rw [norm_mul,norm_pow,hz,one_pow,one_mul] at h2
  unfold revSum at *
  by_contra! hn
  linarith only [h1,h2,hl,hn.1,hn.2]

end


open Finset
open scoped ComplexConjugate

def RSEBound {I Q : Type} [Fintype I] [DecidableEq Q] (X : I → Q) (m : ℕ) : Prop :=
  ∀ t, (univ.filter (fun i => X i=t)).card≤ m

theorem rse_cauchy {I : Type} (s : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ s, f i‖^2≤ (s.card:ℝ)*∑ i ∈ s, ‖f i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ : I => (1:ℝ)) (fun i => ‖f i‖)
  apply le_trans (pow_le_pow_left₀ (by positivity) (norm_sum_le s f) 2)
  simpa using h

theorem rse_multi {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {X : I → J} {m : ℕ} (hx : RSEBound X m) (f : J → ℝ) (hf : ∀ t, 0≤ f t) :
    ∑ i, f (X i) ≤ (m:ℝ)*∑ t, f t := by
  rw [← sum_fiberwise univ X (fun i => f (X i)),mul_sum]
  refine sum_le_sum (fun t _ => ?_)
  have he : ∑ i ∈ univ.filter (fun i => X i=t), f (X i) =
      ∑ _i ∈ univ.filter (fun i => X i=t), f t :=
    sum_congr rfl (fun _ hi => congrArg f (mem_filter.mp hi).2)
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx t) (hf t)

theorem rse_orthogonal {I : Type} [Fintype I] {Q m : ℕ} [NeZero Q]
    {X : I → ZMod Q} (hx : RSEBound X m) :
    (∑ t, ‖revSum X t‖^2) ≤ (Q:ℝ)*Fintype.card I*m := by
  classical
  have he (t : ZMod Q) :
      ((‖revSum X t‖^2:ℝ):ℂ)=
        ∑ a, ∑ b, ZMod.stdAddChar (t*(X a-X b)) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [sub_eq_add_neg,mul_add,mul_neg,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj,revSum,map_sum,← Finset.mul_sum,← Finset.sum_mul]
  have hs (a : I) : (∑ t : ZMod Q, ∑ b, ZMod.stdAddChar (t*(X a-X b)))=
      ((univ.filter (fun b => X b=X a)).card:ℂ)*Q := by
    rw [sum_comm]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q),ZMod.card,
      sub_eq_zero,Nat.cast_ite,Nat.cast_zero]
    have hfilter : univ.filter (fun b => X a=X b)=univ.filter (fun b => X b=X a) :=
      filter_congr (fun _ _ => eq_comm)
    rw [← sum_filter,hfilter,sum_const,nsmul_eq_mul]
  have ht : (∑ t, ‖revSum X t‖^2)=
      ∑ a, ((univ.filter (fun b => X b=X a)).card:ℝ)*Q := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    simp only [he]
    rw [sum_comm]
    simp only [hs,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [ht]
  calc
    _ ≤ ∑ _a : I, (m:ℝ)*Q := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hx (X a)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul];ring

theorem rse_bilinear {I : Type} [Fintype I] {Q m : ℕ} [NeZero Q]
    {X Y : I → ZMod Q} (hx : RSEBound X m) (hy : RSEBound Y m) :
    ‖∑ i, revSum X (Y i)‖^2 ≤ (Fintype.card I:ℝ)^2*Q*m^2 := by
  apply le_trans (rse_cauchy univ _)
  rw [card_univ]
  calc
    _ ≤ (Fintype.card I:ℝ)*(m*∑ t, ‖revSum X t‖^2) :=
      mul_le_mul_of_nonneg_left (rse_multi hy (fun t => ‖revSum X t‖^2)
        (fun _ => sq_nonneg _)) (by positivity)
    _ ≤ (Fintype.card I:ℝ)*(m*((Q:ℝ)*Fintype.card I*m)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rse_orthogonal hx)
        (by positivity)) (by positivity)
    _ = _ := by ring

theorem rse_project {M F m n : ℕ} [NeZero M] [NeZero F]
    (hm : 0< m) (ho : n≤ orderOf (3:ZMod F)) (hd : F ∣ m*M)
    (c : ZMod M) (hc : IsUnit c) :
    RSEBound (fun i : Fin n => c*3^i.val) m := by
  intro t
  let v := fun i : Fin n => ((3:ZMod F)^i.val).val
  let f := fun i : Fin n => m*v i/F
  let S := univ.filter (fun i : Fin n => c*3^i.val=t)
  have maps : Set.MapsTo f ↑S ↑(range m) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos F)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm))
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj h
    have he := hc.mul_right_inj.mp (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm)
    have he' : (3:ℕ)^i.val ≡ 3^j.val [MOD M] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact he)
    have hmod : m*3^i.val ≡ m*3^j.val [MOD F] := Nat.ModEq.of_dvd hd (he'.mul_left' m)
    have hv : m*v i%F=m*v j%F := by
      unfold v
      rw [show (3:ZMod F)=↑(3:ℕ) by norm_num,← Nat.cast_pow,← Nat.cast_pow,
        ZMod.val_natCast,ZMod.val_natCast,Nat.mul_mod_mod,Nat.mul_mod_mod]
      exact hmod
    have h1 := Nat.mod_add_div (m*v i) F
    have h2 := Nat.mod_add_div (m*v j) F
    change m*v i/F=m*v j/F at h
    rw [hv,h,h2] at h1
    have hu := ZMod.val_injective F (Nat.eq_of_mul_eq_mul_left hm h1)
    exact Fin.ext (pow_injOn_Iio_orderOf (lt_of_lt_of_le i.isLt ho)
      (lt_of_lt_of_le j.isLt ho) hu.symm)
  simpa only [card_range] using card_le_card_of_injOn f maps inj

noncomputable def RSEWave (Q c i : ℕ) [NeZero Q] : ℂ :=
  ZMod.stdAddChar ((c:ZMod Q)*3^i)

noncomputable def RSESum (Q c n : ℕ) [NeZero Q] : ℂ :=
  ∑ p : Fin n × Fin n, RSEWave Q c (p.1.val+p.2.val)

def RSEBias (Q c n B : ℕ) [NeZero Q] : Prop :=
  (n:ℝ)^2≤ B*‖RSESum Q c n‖

theorem rse_low {M F m n B c : ℕ} [NeZero M] [NeZero F]
    (hn : 0< n) (hm : 0< m) (ho : n≤ orderOf (3:ZMod F)) (hd : F ∣ m*M)
    (hc : Nat.Coprime c M) (hb : RSEBias M c n B) :
    n^2≤ B^2*M*m^2 := by
  let X := fun i : Fin n => (1:ZMod M)*3^i.val
  let Y := fun i : Fin n => (c:ZMod M)*3^i.val
  have hs : RSESum M c n=∑ i, revSum X (Y i) := by
    unfold RSESum
    rw [Fintype.sum_prod_type]
    simp only [RSEWave,X,Y,revSum,one_mul,pow_add,mul_assoc]
  have ht := rse_bilinear (rse_project hm ho hd 1 isUnit_one)
    (rse_project hm ho hd c ((ZMod.isUnit_iff_coprime _ _).mpr hc))
  rw [Fintype.card_fin,← hs] at ht
  have he := pow_le_pow_left₀ (by positivity) (show (n:ℝ)^2≤ B*‖RSESum M c n‖ from hb) 2
  rw [mul_pow] at he
  have hu : (n:ℝ)^2≤ (B:ℝ)^2*M*m^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)< (n:ℝ)^2 by positivity)
    calc
      _ = ((n:ℝ)^2)^2 := by ring
      _ ≤ (B:ℝ)^2*‖RSESum M c n‖^2 := he
      _ ≤ (B:ℝ)^2*((n:ℝ)^2*M*m^2) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  exact_mod_cast hu

theorem rse_reduce {Q M D c z : ℕ} [NeZero Q] [NeZero M] (hd : 0< D)
    (hq : Q=D*M) (hc : c=D*z) (n : ℕ) : RSESum Q c n=RSESum M z n := by
  apply sum_congr rfl
  intro p _
  let i := p.1.val+p.2.val
  have cast (k Z : ℕ) : (k:ZMod Z)*3^i=↑((k:ℤ)*3^i) := by push_cast; rfl
  change ZMod.stdAddChar ((c:ZMod Q)*3^i)=ZMod.stdAddChar ((z:ZMod M)*3^i)
  rw [cast,cast,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  rw [hq,hc]
  push_cast
  have hm : 0< M := NeZero.pos M
  have hD : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hM : (M:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp

theorem rse_measure {F c n B : ℕ} [NeZero F] [NeZero (F^2)]
    (hn : 0< n) (ho : n≤ orderOf (3:ZMod F)) (hb : RSEBias (F^2) c n B) :
    let D := Nat.gcd (F^2) c
    let J := Nat.gcd F c
    n^2*J≤ B^2*F^2*(D/J) := by
  intro D J
  let M := F^2/D
  let z := c/D
  let m := D/J
  have hf := NeZero.pos F
  have hd : 0< D := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hj : 0< J := Nat.gcd_pos_of_pos_left _ hf
  have hdiv : J ∣ D := Nat.gcd_dvd_gcd_of_dvd_left c (dvd_pow_self F (by decide))
  have he : J*m=D := Nat.mul_div_cancel' hdiv
  have he' : D*M=F^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0< m := Nat.div_pos (Nat.le_of_dvd hd hdiv) hj
  have hmp : 0< M := Nat.div_pos (Nat.le_of_dvd (by positivity)
    (Nat.gcd_dvd_left _ _)) hd
  have : NeZero M := ⟨hmp.ne'⟩
  have hcop : z.Coprime M := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hfm : F ∣ m*M := by
    obtain ⟨k,hk⟩ := (show J ∣ F from Nat.gcd_dvd_left _ _)
    refine ⟨k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hj
    rw [← mul_assoc,he,he',pow_two]
    nlinarith only [congrArg (fun t : ℕ => F*t) hk]
  unfold RSEBias at hb
  rw [rse_reduce hd he'.symm
    (show c=D*z from (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm)] at hb
  have h1 := rse_low hn hm ho hfm hcop (B:=B) hb
  change n^2*J≤ B^2*F^2*m
  calc
    _ ≤ B^2*M*m^2*J := Nat.mul_le_mul_right _ h1
    _ = B^2*(J*m*M)*m := by ring
    _ = _ := by rw [he,he']

theorem rse_sine {Q : ℕ} [NeZero Q] (v : ZMod Q) (hv : 2*v.val≤ Q) :
    0≤ (ZMod.stdAddChar v).im := by
  have hp := Real.pi_pos
  have hq : (0:ℝ)< Q := by exact_mod_cast NeZero.pos Q
  have ht : 2*(v.val:ℝ)≤ Q := by exact_mod_cast hv
  have h1 : 2*Real.pi*v.val/Q≤ Real.pi := by
    apply (div_le_iff₀ hq).mpr
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h1
  have he : ((v.val:ℤ):ZMod Q)=v := by simp
  rw [← he,ZMod.stdAddChar_coe,Complex.exp_im]
  generalize v.val=t at *
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.div_ofReal_im]
  simpa [Complex.mul_re,Complex.mul_im] using h2

theorem rse_select {Q c n : ℕ} [NeZero Q]
    (h : ∀ i<2*n, 2*((c*3^i)%Q)≤ Q) :
    ∃ f : ℕ, 0< f ∧ f≤2 ∧ RSEBias Q (f*c) n 3 := by
  let X := fun p : Fin n × Fin n => (c:ZMod Q)*3^(p.1.val+p.2.val)
  have ha (p : Fin n × Fin n) : 0≤ (1*ZMod.stdAddChar (X p)).im := by
    rw [one_mul]
    apply rse_sine
    unfold X
    rw [show (c:ZMod Q)*3^(p.1.val+p.2.val)=↑(c*3^(p.1.val+p.2.val):ℕ) by push_cast;rfl,
      ZMod.val_natCast]
    exact h _ (by omega)
  have he (f : ℕ) : revSum X f=RSESum Q (f*c) n := by
    simp only [revSum,X,RSESum,RSEWave,Nat.cast_mul,mul_assoc]
  have hl := cube_frequency X 1 norm_one ha
  rw [Fintype.card_prod,Fintype.card_fin,← sq,Nat.cast_pow] at hl
  rcases hl with hh|hh
  · refine ⟨1,by decide,by decide,?_⟩
    unfold RSEBias
    rw [← he,Nat.cast_one]
    simpa using hh
  refine ⟨2,by decide,by decide,?_⟩
  unfold RSEBias
  rw [← he,Nat.cast_ofNat]
  simpa using hh

theorem rse_window (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖=1) (t n : ℕ) :
    ‖(∑ i : Fin n, z i.val) - ∑ i : Fin n, z (i.val+t)‖≤2*(t:ℝ) := by
  have bound (k : ℕ) : ‖∑ i ∈ range t, z (k+i)‖≤ (t:ℝ) := by
    apply le_trans (norm_sum_le _ _)
    simp [hz]
  have he : (∑ i : Fin n, z i.val) - ∑ i : Fin n, z (i.val+t) =
      (∑ i ∈ range t, z (0+i)) - ∑ i ∈ range t, z (n+i) := by
    rw [sub_eq_sub_iff_add_eq_add]
    have h1 : (∑ i : Fin n, z i.val)=∑ i ∈ range n, z i := Fin.sum_univ_eq_sum_range z n
    have h2 : (∑ i : Fin n, z (i.val+t))=∑ i ∈ range n, z (t+i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun i _ => by rw [add_comm])
    simp only [h1,h2,zero_add,← sum_range_add,add_comm n t]
  rw [he]
  linarith only [norm_sub_le (∑ i ∈ range t, z (0+i)) (∑ i ∈ range t, z (n+i)),
    bound 0,bound n]

theorem rse_shift {Q : ℕ} [NeZero Q] (n c t : ℕ) :
    ‖RSESum Q c n-RSESum Q (c*3^t) n‖≤2*(t:ℝ)*n := by
  unfold RSESum
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _i : Fin n, 2*(t:ℝ) := by
      refine sum_le_sum (fun i _ => ?_)
      have h := rse_window (fun j => RSEWave Q c (i.val+j))
        (fun j => cb_norm _) t n
      have he (j : Fin n) : RSEWave Q c (i.val+(j.val+t))=
          RSEWave Q (c*3^t) (i.val+j.val) := by
        unfold RSEWave
        rw [← add_assoc,add_comm _ t,pow_add,Nat.cast_mul,Nat.cast_pow]
        push_cast
        rw [mul_assoc]
      simpa only [he] using h
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem rse_correlation {I : Type} [Fintype I] (Z : I → ℕ → ℂ) (J : ℕ) :
    ∑ i, ‖∑ a ∈ range J, Z i a‖^2 =
      ∑ a ∈ range J, ∑ b ∈ range J, (∑ i, Z i a*conj (Z i b)).re := by
  have he (i : I) : ‖∑ a ∈ range J, Z i a‖^2 =
      ∑ a ∈ range J, ∑ b ∈ range J, (Z i a*conj (Z i b)).re := by
    rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
    simp only [map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  simp only [he,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

theorem rse_group {Q n c d B J : ℕ} [NeZero Q]
    (hb : RSEBias Q c n B) (hd : 8*B*J*d≤ n) :
    3*(J:ℝ)*n^2≤4*B*‖∑ a ∈ range J, RSESum Q (c*3^(a*d)) n‖ := by
  let S := RSESum Q c n
  let U := fun a : ℕ => RSESum Q (c*3^(a*d)) n
  have h1 : ‖(J:ℂ)*S-∑ a ∈ range J, U a‖≤ (J:ℝ)*(2*(J:ℝ)*d*n) := by
    have he : (J:ℂ)*S=∑ _a ∈ range J, S := by rw [sum_const,card_range,nsmul_eq_mul]
    rw [he,← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _a ∈ range J, 2*(J:ℝ)*d*n := by
        refine sum_le_sum (fun a ha => ?_)
        apply le_trans (rse_shift n c (a*d))
        rw [Nat.cast_mul,← mul_assoc]
        have := (mem_range.mp ha).le
        gcongr
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have h2 : (J:ℝ)*‖S‖≤ J*(2*(J:ℝ)*d*n)+‖∑ a ∈ range J, U a‖ := by
    have hu := norm_add_le ((J:ℂ)*S-∑ a ∈ range J, U a) (∑ a ∈ range J, U a)
    rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hu
    linarith only [hu,h1]
  have h3 : (8:ℝ)*B*J*d≤ n := by exact_mod_cast hd
  have h4 : (n:ℝ)^2≤ B*‖S‖ := hb
  change 3*(J:ℝ)*n^2≤4*B*‖∑ a ∈ range J, U a‖
  linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) J),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) B),
    mul_le_mul_of_nonneg_right h3 (show (0:ℝ)≤ (J:ℝ)*n by positivity)]

theorem rse_large_pair {I : Type} [Fintype I] {B J : ℕ} (hB : 0< B)
    (hJ : J=4*B^2) (hi : 0< Fintype.card I) (Z : I → ℕ → ℂ)
    (hz : ∀ i a, ‖Z i a‖=1)
    (h : 3*(J:ℝ)*Fintype.card I≤4*B*‖∑ a ∈ range J, ∑ i, Z i a‖) :
    ∃ a b : ℕ, a< J ∧ b< J ∧ a≠b ∧
      (Fintype.card I:ℝ)≤ J*‖∑ i, Z i a*conj (Z i b)‖ := by
  let N := (Fintype.card I:ℝ)
  have hn : 0< N := by unfold N;positivity
  have hj : 0< (J:ℝ) := by rw [hJ];positivity
  by_contra! hn'
  have hp (a b : ℕ) (ha : a< J) (hb : b< J) :
      (∑ i, Z i a*conj (Z i b)).re≤ (if b=a then N else 0)+N/J := by
    apply le_trans (Complex.re_le_norm _)
    by_cases he : b=a
    · rw [if_pos he]
      apply le_trans (norm_sum_le _ _)
      simp only [norm_mul,RCLike.norm_conj,hz,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    rw [if_neg he,zero_add,le_div_iff₀ hj,mul_comm]
    exact (hn' a b ha hb (Ne.symm he)).le
  have hu : ∑ i, ‖∑ a ∈ range J, Z i a‖^2≤2*J*N := by
    rw [rse_correlation]
    calc
      _ ≤ ∑ a ∈ range J, ∑ b ∈ range J, ((if b=a then N else 0)+N/J) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hp a b (mem_range.mp ha) (mem_range.mp hb)
      _ = 2*J*N := by
        have hrow (a : ℕ) (ha : a ∈ range J) :
            ∑ b ∈ range J, ((if b=a then N else 0)+N/J)=2*N := by
          rw [sum_add_distrib,sum_ite_eq',if_pos ha,sum_const,card_range,nsmul_eq_mul,
            mul_div_cancel₀ _ hj.ne',two_mul]
        rw [sum_congr rfl hrow,sum_const,card_range,nsmul_eq_mul]
        ring
  rw [sum_comm] at h
  have hf := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow (4*(B:ℝ))] at hf
  have he := rse_cauchy univ (fun i => ∑ a ∈ range J, Z i a)
  rw [card_univ] at he
  have hl := hf.trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hu hn.le)) (by positivity))
  change (3*(J:ℝ)*N)^2≤ (4*(B:ℝ))^2*(N*(2*J*N)) at hl
  have hJ' : (J:ℝ)=4*(B:ℝ)^2 := by exact_mod_cast hJ
  rw [hJ'] at hl
  linarith only [hl,show 0< (B:ℝ)^4*N^2 by positivity]

theorem rse_diff {Q c n B d J : ℕ} [NeZero Q] (hn : 0< n) (hB : 0< B)
    (hJ : J=4*B^2) (hb : RSEBias Q c n B) (hd : 8*B*J*d≤ n) :
    ∃ r k : ℕ, 0< r ∧ r< J ∧
      RSEBias Q (c*3^k*(3^(r*d)-1)) n J := by
  let Z := fun p : Fin n × Fin n => fun a : ℕ =>
    RSEWave Q (c*3^(a*d)) (p.1.val+p.2.val)
  have hi : Fintype.card (Fin n × Fin n)=n^2 := by rw [Fintype.card_prod,Fintype.card_fin,pow_two]
  have hl : 3*(J:ℝ)*Fintype.card (Fin n × Fin n)≤4*B*‖∑ a ∈ range J, ∑ p, Z p a‖ := by
    rw [hi,Nat.cast_pow]
    exact rse_group hb hd
  obtain ⟨a,b,ha,hb',hne,hs⟩ := rse_large_pair hB hJ (by rw [hi];positivity) Z
    (fun _ _ => cb_norm _) hl
  rw [hi,Nat.cast_pow] at hs
  have step (i j : ℕ) (hi' : i< J) (hj : j< i)
      (hh : (n:ℝ)^2≤ J*‖∑ p, Z p i*conj (Z p j)‖) :
      ∃ r k : ℕ, 0< r ∧ r< J ∧
        RSEBias Q (c*3^k*(3^(r*d)-1)) n J := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hj.le
    refine ⟨r,j*d,by omega,by omega,?_⟩
    have hz (p : Fin n × Fin n) :
        Z p i*conj (Z p j)=
          RSEWave Q (c*3^(j*d)*(3^(r*d)-1)) (p.1.val+p.2.val) := by
      unfold Z RSEWave
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
      congr 1
      rw [hr,add_mul,pow_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast
      ring
    unfold RSEBias RSESum
    simpa only [hz] using hh
  rcases lt_or_gt_of_ne hne with h1|h1
  · apply step b a hb' h1
    have hc : (∑ p, Z p b*conj (Z p a))=conj (∑ p, Z p a*conj (Z p b)) := by
      simp only [map_sum,map_mul,starRingEnd_self_apply,mul_comm]
    rw [hc,RCLike.norm_conj]
    exact hs
  exact step a b ha h1 hs

/-- The third correlation uses a multiple of the actual second shift. -/
theorem rse_three {Q c n d e : ℕ} [NeZero Q] (hn : 0< n)
    (hd : 864*d≤ n) (he : 4478976*e≤ n) (hb : RSEBias Q c n 3) :
    ∃ r s t i j k : ℕ, 0< r ∧ r<36 ∧ 0< s ∧ s<5184 ∧ s ∣ t ∧ 0< t ∧ t<186624 ∧
      RSEBias Q (c*3^i*(3^(r*d)-1)) n 36 ∧
      RSEBias Q (c*3^j*(3^(t*e)-1)) n 36 ∧
      RSEBias Q (c*3^k*((3^(r*d)-1)*(3^(s*e)-1))) n 5184 := by
  obtain ⟨r,i,hr,hr',h1⟩ :=
    rse_diff (J:=36) (d:=d) hn (by decide) (by decide) hb hd
  obtain ⟨s,k,hs,hs',h2⟩ :=
    rse_diff (J:=5184) (d:=e) hn (by decide) (by decide) h1 (by omega)
  have hh : 8*3*36*(s*e)≤ n := by
    have := Nat.mul_le_mul_right e hs'.le
    omega
  obtain ⟨z,j,hz,hz',h3⟩ :=
    rse_diff (J:=36) (d:=s*e) hn (by decide) (by decide) hb hh
  have ht : z*s<186624 := Nat.mul_lt_mul_of_lt_of_lt hz' hs'
  refine ⟨r,s,z*s,i,j,i+k,hr,hr',hs,hs',dvd_mul_left _ _,by positivity,ht,h1,?_,?_⟩
  · rw [mul_assoc z s e]
    exact h3
  rw [pow_add,show c*(3^i*3^k)*((3^(r*d)-1)*(3^(s*e)-1))=
      c*3^i*(3^(r*d)-1)*3^k*(3^(s*e)-1) by ring]
  exact h2

theorem rct_linear (x : ℤ) (k : ℕ) :
    (x-1)^2 ∣ x^k-1-k*(x-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨x*j+k,?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination (norm := ring) x*hj

theorem rct_strip {x M C : ℤ} {k : ℕ} (he : M ∣ x^k-1)
    (hv : M ∣ (x-1)^2*C) : M ∣ k*(x-1)*C := by
  have hh := dvd_trans hv (mul_dvd_mul_right (rct_linear x k) C)
  have ht := dvd_sub (dvd_mul_of_dvd_left he C) hh
  convert ht using 1 <;> try rfl
  ring

/-- Extra loss on passing from F to the denominator of a phase modulo F squared. -/
def RSSLoss (F c : ℕ) : ℕ := Nat.gcd (F^2) c/Nat.gcd F c

theorem rss_loss {F c : ℕ} (hf : 0< F) :
    Nat.gcd F c*RSSLoss F c=Nat.gcd (F^2) c ∧ RSSLoss F c ∣ F ∧
      Nat.Coprime (RSSLoss F c) (F/Nat.gcd F c) := by
  let J := Nat.gcd F c
  let D := Nat.gcd (F^2) c
  have hj : 0< J := Nat.gcd_pos_of_pos_left _ hf
  have hv : J ∣ D := Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_pow_self _ (by decide))
  have he : J*RSSLoss F c=D := Nat.mul_div_cancel' hv
  have hd : D ∣ J*F := by
    unfold J
    rw [← Nat.gcd_mul_right,← sq]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have hm : RSSLoss F c ∣ c/J :=
    (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right F c)).mpr (by rw [he];exact Nat.gcd_dvd_right _ _)
  refine ⟨he,Nat.dvd_of_mul_dvd_mul_left hj (by rw [he];exact hd),?_⟩
  exact (Nat.coprime_div_gcd_div_gcd hj).symm.of_dvd_left hm

theorem rss_concentrate {F c S a : ℕ} (hf : 0< F) (hd : F ∣ S)
    (h : Nat.gcd (F^2) c ∣ a*S) :
    RSSLoss F c ∣ a*Nat.gcd F (S/F) := by
  let J := Nat.gcd F c
  have hj : 0< J := Nat.gcd_pos_of_pos_left _ hf
  have hx : J ∣ F := Nat.gcd_dvd_left _ _
  obtain ⟨he,hm,hc⟩ := rss_loss (c:=c) hf
  have hz : RSSLoss F c ∣ a*(S/F) := by
    apply hc.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hj
    rw [he,show J*(a*(S/F)*(F/J))=a*S by
      calc
        _ = a*((J*(F/J))*(S/F)) := by ring
        _ = _ := by rw [Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hd]]
    exact h
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right hm _) hz


theorem rss_step {F L r d c : ℕ} (hf : 0< F) (hd : d ∣ L) (hs : F ∣ 3^L-1) :
    RSSLoss F (c*(3^(r*d)-1)) ∣ c*r*Nat.gcd F ((3^L-1)/F) := by
  let D := Nat.gcd (F^2) (c*(3^(r*d)-1))
  have h1 : D ∣ c*(3^(r*L)-1) := dvd_trans (Nat.gcd_dvd_right _ _)
    (mul_dvd_mul_left c (Nat.pow_sub_one_dvd_pow_sub_one 3 (mul_dvd_mul_left r hd)))
  have h2 : D ∣ (3^L-1)^2 := dvd_trans (Nat.gcd_dvd_left _ _) (pow_dvd_pow_of_dvd hs _)
  apply rss_concentrate hf hs
  rw [← Int.natCast_dvd_natCast] at h1 h2 ⊢
  rw [Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide))] at h1
  rw [Nat.cast_pow,Nat.cast_sub (one_le_pow₀ (by decide))] at h2
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide))]
  push_cast at h1 h2 ⊢
  rw [mul_comm r L,pow_mul] at h1
  have h3 := dvd_trans h2 (rct_linear (3^L) r)
  have he := dvd_sub h1 (dvd_mul_of_dvd_right h3 (c:ℤ))
  convert he using 1 <;> try rfl
  ring

theorem rss_scale {F c z : ℕ} (hz : Nat.Coprime z F) :
    RSSLoss F (z*c)=RSSLoss F c := by
  unfold RSSLoss
  rw [(hz.pow_right 2).gcd_mul_left_cancel_right,hz.gcd_mul_left_cancel_right]

theorem rss_pair_gcd {F A B X Y : ℕ} (hab : F=A*B) :
    Nat.gcd F (Nat.gcd X Y) ∣ Nat.gcd A Y*Nat.gcd B X := by
  let m := Nat.gcd F (Nat.gcd X Y)
  have hx : m ∣ X := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hy : m ∣ Y := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  rw [← Nat.gcd_mul_right,← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_gcd (by rw [← hab];exact Nat.gcd_dvd_left _ _)
    (dvd_mul_of_dvd_right hx _)) (dvd_mul_of_dvd_left hy _)

theorem rss_double {F L r s d e f A B : ℕ} (hf : 0< F) (hab : F=A*B)
    (hd : d ∣ L) (he : e ∣ L) (hs : F ∣ 3^L-1) :
    RSSLoss F (f*((3^(r*d)-1)*(3^(s*e)-1))) ∣
      f*r*s*Nat.gcd F ((3^L-1)/F)*(Nat.gcd A (3^(s*e)-1)*Nat.gcd B (3^(r*d)-1)) := by
  let X := 3^(r*d)-1
  let Y := 3^(s*e)-1
  let E := Nat.gcd F ((3^L-1)/F)
  let m := RSSLoss F (f*(X*Y))
  have h1 : m ∣ f*X*s*E := by
    unfold m
    rw [← mul_assoc]
    exact rss_step hf he hs
  have h2 : m ∣ f*Y*r*E := by
    unfold m
    rw [mul_comm X Y,← mul_assoc]
    exact rss_step hf hd hs
  have hm : m ∣ F := (rss_loss hf).2.1
  apply dvd_trans _ (mul_dvd_mul_left _ (rss_pair_gcd hab))
  change m ∣ f*r*s*E*Nat.gcd F (Nat.gcd X Y)
  rw [← Nat.gcd_mul_left (f*r*s*E) F (Nat.gcd X Y),← Nat.gcd_mul_left (f*r*s*E) X Y]
  refine Nat.dvd_gcd (dvd_mul_of_dvd_right hm _) (Nat.dvd_gcd ?_ ?_)
  · rw [show f*r*s*E*X=f*X*s*E*r by ring]
    exact dvd_mul_of_dvd_left h1 _
  rw [show f*r*s*E*Y=f*Y*r*E*s by ring]
  exact dvd_mul_of_dvd_left h2 _

theorem rss_first {F A B X c : ℕ} (hab : F=A*B) (hc : Nat.Coprime A B)
    (ha : A ∣ X) (hx : X ∣ c) :
    A*Nat.gcd B X ∣ Nat.gcd F c := by
  apply Nat.dvd_gcd
  · rw [hab]
    exact mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
  exact dvd_trans ((hc.of_dvd_right (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd
    ha (Nat.gcd_dvd_right _ _)) hx

theorem rss_offset {F L u K z : ℕ} (hl : 0< L) (hs : F ∣ 3^L-1) (hk : Nat.Coprime K F) :
    RSSLoss F (K*3^u*z)=RSSLoss F z := by
  have h3 : Nat.Coprime 3 F := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have h0 := dvd_trans h hs
    have h1 := dvd_pow_self 3 hl.ne'
    have h2 : 0< (3:ℕ)^L := by positivity
    omega
  exact rss_scale (hk.mul_left (h3.pow_left _))

theorem rss_single {F L K n f i r d A B : ℕ} [NeZero F] [NeZero (F^2)]
    (hl : 0< L) (hs : F ∣ 3^L-1) (hk : Nat.Coprime K F)
    (ho : n≤ orderOf (3:ZMod F)) (hn : 0< n)
    (hab : F=A*B) (hc : Nat.Coprime A B)
    (hd : d ∣ L) (ha : A ∣ 3^d-1)
    (hf : 0< f) (hr : 0< r)
    (hb : RSEBias (F^2) (f*K*3^i*(3^(r*d)-1)) n 36) :
    n^2*(A*Nat.gcd B (3^(r*d)-1))≤36^2*F^2*(f*r*Nat.gcd F ((3^L-1)/F)) := by
  have hF := NeZero.pos F
  have hE := Nat.gcd_pos_of_pos_left ((3^L-1)/F) hF
  let X := 3^(r*d)-1
  let c := f*K*3^i*X
  have hh : A ∣ X := dvd_trans ha (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left d r))
  have hu := rss_first hab hc hh (dvd_mul_left X (f*K*3^i))
  have hm : RSSLoss F c ∣ f*r*Nat.gcd F ((3^L-1)/F) := by
    rw [show c=K*3^i*(f*X) by unfold c;ring,rss_offset hl hs hk]
    exact rss_step hF hd hs
  have hp : 0< Nat.gcd F c := Nat.gcd_pos_of_pos_left _ hF
  apply le_trans (Nat.mul_le_mul_left (n^2) (Nat.le_of_dvd hp hu))
  exact (rse_measure hn ho hb).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hm))

theorem rss_two {F L K n f i r s d e A B : ℕ} [NeZero F] [NeZero (F^2)]
    (hl : 0< L) (hs : F ∣ 3^L-1) (hk : Nat.Coprime K F)
    (ho : n≤ orderOf (3:ZMod F)) (hn : 0< n) (hab : F=A*B)
    (hd : d ∣ L) (he : e ∣ L) (ha : A ∣ 3^d-1) (hb : B ∣ 3^e-1)
    (hf : 0< f) (hr : 0< r) (hw : 0< s)
    (h : RSEBias (F^2) (f*K*3^i*((3^(r*d)-1)*(3^(s*e)-1))) n 5184) :
    n^2*F≤5184^2*F^2*(f*r*s*Nat.gcd F ((3^L-1)/F)*
      (Nat.gcd A (3^(s*e)-1)*Nat.gcd B (3^(r*d)-1))) := by
  have hF := NeZero.pos F
  have hA : 0< A := Nat.pos_of_dvd_of_pos (by rw [hab];exact dvd_mul_right _ _) hF
  have hB : 0< B := Nat.pos_of_dvd_of_pos (by rw [hab];exact dvd_mul_left _ _) hF
  have hE := Nat.gcd_pos_of_pos_left ((3^L-1)/F) hF
  let X := 3^(r*d)-1
  let Y := 3^(s*e)-1
  let c := f*K*3^i*(X*Y)
  have hx : A ∣ X := dvd_trans ha (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left d r))
  have hy : B ∣ Y := dvd_trans hb (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left e s))
  have hxy : F ∣ c := dvd_mul_of_dvd_right (by rw [hab];exact mul_dvd_mul hx hy) _
  have hv : F ∣ Nat.gcd F c := Nat.dvd_gcd (dvd_refl _) hxy
  have hm : RSSLoss F c ∣ f*r*s*Nat.gcd F ((3^L-1)/F)*(Nat.gcd A Y*Nat.gcd B X) := by
    rw [show c=K*3^i*(f*(X*Y)) by unfold c;ring,rss_offset hl hs hk]
    exact rss_double hF hab hd he hs
  have hp : 0< Nat.gcd F c := Nat.gcd_pos_of_pos_left _ hF
  have hP := Nat.gcd_pos_of_pos_left Y hA
  have hR := Nat.gcd_pos_of_pos_left X hB
  apply le_trans (Nat.mul_le_mul_left (n^2) (Nat.le_of_dvd hp hv))
  exact (rse_measure hn ho h).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hm))

theorem rss_join {F n A B P R E f r s t : ℕ}
    (hF : 0< F) (hab : F=A*B) (hp : 0< P) (hr : 0< R)
    (hf : f≤2) (hl : r≤36) (hs : s≤5184) (ht : t≤186624)
    (h1 : n^2*(A*R)≤36^2*F^2*(f*r*E))
    (h2 : n^2*(B*P)≤36^2*F^2*(f*t*E))
    (h3 : n^2*F≤5184^2*F^2*(f*r*s*E*(P*R))) :
    n^6≤2^89*F^4*E^3 := by
  have h4 : 36^4*5184^2*f^3*r^2*s*t≤2^89 := by
    calc
      _ ≤ 36^4*5184^2*2^3*36^2*5184*186624 := by gcongr
      _ ≤ _ := by decide
  apply le_of_mul_le_mul_right _ (show 0< F^2*(P*R) by positivity)
  calc
    _ = n^2*(A*R)*(n^2*(B*P))*(n^2*F) := by rw [hab];ring
    _ ≤ (36^2*F^2*(f*r*E))*(36^2*F^2*(f*t*E))*(5184^2*F^2*(f*r*s*E*(P*R))) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (36^4*5184^2*f^3*r^2*s*t)*(F^4*E^3*(F^2*(P*R))) := by ring
    _ ≤ 2^89*(F^4*E^3*(F^2*(P*R))) := Nat.mul_le_mul_right _ h4
    _ = _ := by ring

/-- The two single comparisons absorb exactly the two cross factors. -/
theorem rss_interval {F L K n d e A B : ℕ} (hF : 0< F) (hl : 0< L)
    (hs : F ∣ 3^L-1) (hk : Nat.Coprime K F)
    (ho : n≤ orderOf (3:ZMod F)) (hn : 0< n)
    (hab : F=A*B) (hc : Nat.Coprime A B)
    (hd : d ∣ L) (he : e ∣ L) (ha : A ∣ 3^d-1) (hb : B ∣ 3^e-1)
    (hw : 864*d≤ n) (hz : 4478976*e≤ n)
    (hv : ∀ i<2*n, 2*((K*3^i)%(F^2))≤ F^2) :
    n^6≤2^89*F^4*Nat.gcd F ((3^L-1)/F)^3 := by
  have : NeZero F := ⟨hF.ne'⟩
  have : NeZero (F^2) := ⟨by positivity⟩
  have hA : 0< A := Nat.pos_of_dvd_of_pos (by rw [hab];exact dvd_mul_right _ _) hF
  have hB : 0< B := Nat.pos_of_dvd_of_pos (by rw [hab];exact dvd_mul_left _ _) hF
  obtain ⟨f,hf,hf',hu⟩ := rse_select hv
  obtain ⟨r,s,t,i,j,k,hr,hr',hs0,hs',hst,ht0,ht',h1,h2,h3⟩ :=
    rse_three hn hw hz hu
  have m1 := rss_single hl hs hk ho hn hab hc hd ha hf hr h1
  have m2 := rss_single hl hs hk ho hn (hab.trans (mul_comm A B)) hc.symm he hb hf ht0 h2
  have m3 := rss_two hl hs hk ho hn hab hd he ha hb hf hr hs0 h3
  have hv' : Nat.gcd A (3^(s*e)-1) ∣ Nat.gcd A (3^(t*e)-1) :=
    Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.pow_sub_one_dvd_pow_sub_one 3
      (mul_dvd_mul_right hst e))
  exact rss_join hF hab (Nat.gcd_pos_of_pos_left _ hA) (Nat.gcd_pos_of_pos_left _ hB)
    hf' hr'.le hs'.le ht'.le m1
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hA) hv'))) m2) m3

theorem rsq_order {C L : ℕ} (hC : 0< C) (hL : 0< L) (h : C ∣ 3^L-1) :
    0< orderOf (3:ZMod C) ∧ orderOf (3:ZMod C)≤ C ∧ orderOf (3:ZMod C) ∣ L ∧
    C ∣ 3^(orderOf (3:ZMod C))-1 := by
  have : NeZero C := ⟨hC.ne'⟩
  have hd := (arc_order C L).mpr h
  refine ⟨Nat.pos_of_dvd_of_pos hd hL,?_,hd,(arc_order _ _).mp dvd_rfl⟩
  simpa only [Nat.card_eq_fintype_card,ZMod.card] using (orderOf_le_card : orderOf (3:ZMod C) ≤ Nat.card (ZMod C))

theorem rsq_growth {n : ℕ} (h : 32≤ n) : 8*(16*n)^4<3^(2*n) := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 2*(16*(n+1))≤3*(16*n) := by omega
    have h2 := Nat.pow_le_pow_left h1 4
    rw [mul_pow,mul_pow 3] at h2
    rw [Nat.mul_succ 2,pow_add]
    omega

theorem rsq_near {a b W N : ℕ} (hW : 0< W)
    (h : 2*(b%N)< N) (hu : 2*a*N<2*b*W+N) (hl : 2*b*W<2*a*N+N) :
    2*(a%W)≤ W := by
  by_contra! hc
  rcases le_or_gt (b/N) (a/W) with h1|h1
  · have h2 : 2*b ≤ N+2*(N*(a/W)) := by
      have hx := Nat.mul_le_mul_left N h1
      have hy := Nat.mod_add_div b N
      omega
    have h3 := Nat.mul_le_mul_right N (show W+1+2*(W*(a/W)) ≤ 2*a by
      have hy := Nat.mod_add_div a W
      omega)
    nlinarith only [h3, Nat.mul_le_mul_right W h2, hu]
  have h2 : N*(a/W+1)≤ b := by
    exact (Nat.mul_le_mul_left N h1).trans (Nat.mul_div_le b N)
  have h3 : a+1≤ W*(a/W+1) := by
    have hx := Nat.mod_lt a hW
    have hy := Nat.mod_add_div a W
    rw [Nat.mul_succ]; omega
  nlinarith only [Nat.mul_le_mul_right N h3,Nat.mul_le_mul_right W h2,hl]

theorem rsq_margin {h i F : ℕ} (hh : 256≤2*h) (hf : F< (2*h)^2) (hi : i<2*(2*h/8)) :
    8*3^i*F^2<3^h := by
  let n := 2*h/8
  have hn : 32≤ n := by unfold n;omega
  have hn' : 2*h≤16*n := by unfold n;omega
  have hf' : F^2≤ (16*n)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (hf.le.trans (Nat.pow_le_pow_left hn' 2)) 2
  calc
    _ = 3^i*(8*F^2) := by ring
    _ ≤ 3^i*(8*(16*n)^4) := by gcongr
    _ < 3^i*3^(2*n) := Nat.mul_lt_mul_of_pos_left (rsq_growth hn) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold n;omega)

theorem rsq_transfer {L h F K X : ℕ} (hl : L=2*h) (hL : 256≤ L)
    (hF : 0< F) (hf : F< L^2) (hd : ∀ t≤ L,2*(X%3^t)<3^t)
    (hu : K*3^L≤ X*F^2+4*3^h*F^2) (hv : X*F^2≤ K*3^L+4*3^h*F^2) :
    ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2 := by
  subst L
  intro i hi
  have hs : i+(2*h-i)=2*h := by omega
  have hb : 2*((X*3^i)%3^(2*h))<3^(2*h) := by
    rw [← hs,pow_add,mul_comm X,Nat.mul_mod_mul_left,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (hd _ (Nat.sub_le _ _)) (by positivity)
  have hm : 2*3^i*(4*3^h*F^2)<3^(2*h) := by
    rw [show 2*h=h+h by omega,pow_add]
    convert Nat.mul_lt_mul_of_pos_right (rsq_margin hL hf hi) (by positivity : 0<3^h) using 1
    ring
  apply rsq_near (by positivity) hb
  · nlinarith only [Nat.mul_le_mul_left (2*3^i) hu, hm]
  nlinarith only [Nat.mul_le_mul_left (2*3^i) hv, hm]

theorem rsq_quantity {L F E n d e : ℕ}
    (he : 0< E) (hl : L≤ F) (hm : L≤9*n)
    (hd : d^2≤8*F) (hb : e^2≤ F)
    (ha : 864*d≤ n → 4478976*e≤ n → n^6≤2^89*F^4*E^3) :
    L^6≤2^109*F^4*E^3 := by
  have h1 : 1≤ E^3 := one_le_pow₀ he
  by_cases hz : 864*d≤ n ∧ 4478976*e≤ n
  · calc
      _ ≤ (9*n)^6 := Nat.pow_le_pow_left hm _
      _ ≤ 9^6*(2^89*F^4*E^3) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (ha hz.1 hz.2)
      _ = (9^6*2^89)*(F^4*E^3) := by ring
      _ ≤ 2^109*(F^4*E^3) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have hq : L^2≤2^52*F := by
    rcases le_or_gt (864*d) n with h|h
    · have h2 : L≤ (9*4478976)*e := by omega
      have h3 := Nat.pow_le_pow_left h2 2
      rw [mul_pow] at h3
      omega
    have h2 : L≤ (9*864)*d := by omega
    have h3 := Nat.pow_le_pow_left h2 2
    rw [mul_pow] at h3
    omega
  calc
    _ = (L^2)^2*L^2 := by ring
    _ ≤ (2^52*F)^2*F^2 := by gcongr
    _ = 2^104*F^4*1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) h1

theorem rsq_segment {L F A B K : ℕ} (hl : 0< L) (hf : 0< F)
    (ho : orderOf (3:ZMod F)=L) (hk : K.Coprime F)
    (ha : F=A*B) (hc : A.Coprime B) (hd : A^2≤8*F) (hb : B^2≤ F)
    (hv : 256≤ L → F< L^2 → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2) :
    L^6≤2^109*F^4*Nat.gcd F ((3^L-1)/F)^3 := by
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  have ho' := (rsq_order hf hl hs).2.1
  rw [ho] at ho'
  have he : 0< Nat.gcd F ((3^L-1)/F) := Nat.gcd_pos_of_pos_left _ hf
  have h1 : 1≤ Nat.gcd F ((3^L-1)/F)^3 := one_le_pow₀ he
  by_cases hL : 256≤ L
  · by_cases hF : F< L^2
    · have hA : A ∣ F := by rw [ha];exact dvd_mul_right _ _
      have hB : B ∣ F := by rw [ha];exact dvd_mul_left _ _
      obtain ⟨_,h2,h3,h4⟩ := rsq_order (Nat.pos_of_dvd_of_pos hA hf) hl (dvd_trans hA hs)
      obtain ⟨_,h5,h6,h7⟩ := rsq_order (Nat.pos_of_dvd_of_pos hB hf) hl (dvd_trans hB hs)
      apply rsq_quantity (n:=L/8) he ho' (by omega)
        ((Nat.pow_le_pow_left h2 2).trans hd) ((Nat.pow_le_pow_left h5 2).trans hb)
      intro h8 h9
      exact rss_interval hf hl hs hk (by omega) (by omega) ha hc h3 h6 h4 h7 h8 h9 (hv hL hF)
    calc
      _ = (L^2)^2*L^2 := by ring
      _ ≤ F^2*F^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_gt hF) _) (Nat.pow_le_pow_left ho' _)
      _ = 1*F^4*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) h1
  calc
    _ ≤ 256^6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^109*1*1 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (one_le_pow₀ hf)) h1

/-- Both signs of the error are allowed. This is a bound on the true length. -/
theorem rsq_length {L h F A B K X g : ℕ} (hl : L=2*h) (hL : 0< L)
    (hf : 0< F) (ho : orderOf (3:ZMod F)=L) (hk : K.Coprime F)
    (ha : F=A*B) (hc : A.Coprime B) (hd : A^2≤8*F) (hb : B^2≤ F)
    (he : Nat.gcd F ((3^L-1)/F)≤4*g)
    (hx : ∀ t≤ L,2*(X%3^t)<3^t)
    (hu : K^2*3^L≤ X*F^2+4*3^h*F^2) (hv : X*F^2≤ K^2*3^L+4*3^h*F^2) :
    L^6≤2^115*F^4*g^3 := by
  calc
    _ ≤ _ := rsq_segment hL hf ho (hk.pow_left 2) ha hc hd hb
      (fun h1 h2 => rsq_transfer hl h1 hf h2 hx hu hv)
    _ ≤ 2^109*F^4*(4*g)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by ring

theorem rsh_candidate {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    let S := 2*(g^2*q)
    let F := RSFDen S V
    RSFData S (3^h) (g*u) (g*v) V ∧
      orderOf (3:ZMod F)=2*h ∧
      Nat.gcd F ((3^(2*h)-1)/F) ∣ 4*g ∧
      MirrorDigits (2*h) ((g*u)^2) ∧
      3^(2*h)=S+1 := by
  dsimp only
  obtain ⟨hu,huv,he,hg,hl,hh,hpow,_⟩ := cover_data hc
  rw [hL] at hpow
  have hs : 3^(2*h)=2*(g^2*q)+1 := by rw [hpow];ring
  have ht : (3^h)^2=2*(g^2*q)+1 := by rw [←pow_mul,mul_comm h];exact hs
  have h1 : 2*(g*u)^2<2*(g^2*q) := by
    rw [mul_pow];exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hh (by positivity)) (by decide)
  have h2 : 2*(g^2*q)<3*(g*u)^2 := by
    rw [mul_pow,mul_left_comm 3,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  have h3 : 2*(g*v)^2=2*(g^2*q)+2*(g*u)^2 := by rw [mul_pow,mul_pow,he];ring
  have hd := rsf_data rfl ht (by positivity) h1 h2 h3 hv
  refine ⟨hd, candidate_signed_full hc.1 hc.2 (by omega : h*2=orderOf (3:ZMod q)) V hv,
    ?_,(mirror_root_digits hc.1 hL.symm).mpr (by rw [←hL];exact hc.2),hs⟩
  have hx := hd.common
  rw [Nat.gcd_mul_left,huv.gcd_eq_one,mul_one] at hx
  rw [hs,Nat.add_sub_cancel]
  exact hx

theorem rsh_length {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    (2*h)^6≤2^115*(RSFDen (2*(g^2*q)) V)^4*g^3 := by
  obtain ⟨hd,ho,he,hx,_⟩ := rsh_candidate hc hL hv
  obtain ⟨A,B,ha,hb,h1,h2⟩ := hd.split
  have hg := (cover_data hc).2.2.2.1
  have hl := period_pos (cover_data hc)
  have hr : 3^(2*h)=(3^h)^2 := by rw [mul_comm 2 h,pow_mul]
  apply rsq_length rfl (by omega) hd.pos ho hd.unit ha hb h1 h2
    (Nat.le_of_dvd (by positivity) he) hx
  · rw [hr]; exact hd.upper
  rw [hr];exact hd.lower

theorem rsh_first {L X : ℕ} (ht : 2*X<3^L) (h9 : 9 ∣ X) (h : ¬MirrorDigits L X) :
    ∃ i : ℕ, 2≤ i ∧ i+1< L ∧ X/3^i%3=2 ∧ MirrorDigits i X := by
  unfold MirrorDigits at h
  push Not at h
  let t := Nat.find h
  have hs : t≤ L ∧ 3^t≤2*(X%3^t) := Nat.find_spec h
  have hn : 2< t := by
    by_contra! hh
    have hd : 3^t ∣ X := dvd_trans (pow_dvd_pow 3 hh) h9
    have hx := hs.2
    rw [Nat.mod_eq_zero_of_dvd hd] at hx
    have : 0< (3:ℕ)^t := by positivity
    omega
  have hl : t< L := by
    have hx := hs.2
    have hb := Nat.mod_le X (3^t)
    exact lt_of_le_of_ne hs.1 (fun he => by rw [he] at hx hb;omega)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have hm : MirrorDigits i X := by
    intro k hk
    by_contra! hc
    have hj : t≤ k := Nat.find_min' h ⟨by omega,hc⟩
    omega
  refine ⟨i,by omega,by omega,?_,hm⟩
  have hx := hs.2
  rw [hi,pow_succ] at hx
  have hh := Nat.mod_add_div (X%(3^i*3)) (3^i)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at hh
  have hr := hm i (le_refl _)
  have hu := Nat.mod_lt (X/3^i) (by decide : 0<3)
  by_contra! hb
  have := Nat.mul_le_mul_left (3^i) (by omega : X/3^i%3≤1)
  rw [mul_one] at this
  omega

/-- Both endpoints and the first two low digits are excluded from the witness. -/
theorem rsh_escape {u v q g h V : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u))
    (hbad : 2^115*(RSFDen (2*(g^2*q)) V)^4*g^3< (2*h)^6) :
    ∃ i : ℕ, 2≤ i ∧ i+1<2*h ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2) := by
  have hf : ¬MirrorDigits (2*h) ((g*u)^2) := by
    intro hd
    have hc : CoverHit u v q g := by
      refine ⟨hs,?_⟩
      rw [hL]
      exact (mirror_root_digits hs hL.symm).mp hd
    exact (not_lt_of_ge (rsh_length hc hL hv)) hbad
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^(2*h) := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0<2*h := by
    by_contra! hn
    rw [show 2*h=0 by omega] at hbad
    norm_num at hbad
  have hx : 2*(g*v)^2+1=2*(g*u)^2+3^(2*h) := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hx).1 2) hf

def RSHSurvives (u v q g : ℕ) : Prop :=
  ∀ h V : ℕ, orderOf (3:ZMod q)=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    (2*h)^6≤2^115*(RSFDen (2*(g^2*q)) V)^4*g^3

theorem rsh_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g : ℕ, ¬(CoverHit u v q g ∧ RSHSurvives u v q g) := by
  rw [exact_reduction]
  constructor
  · exact fun hh u v q g h => hh u v q g (cover_data h.1)
  intro hh u v q g h
  obtain ⟨hu,hc,he,hg,hl,hm,hp,ha⟩ := h
  have hc' : CoverHit u v q g := ⟨⟨hu,hc,he,hg,hl,hm,hp⟩,ha⟩
  exact hh u v q g ⟨hc',fun _ _ hL hv => rsh_length hc' hL hv⟩

open Finset

theorem rsv_shift {w : ℕ → ℂ} {P : ℕ} (hp : ∀ i, w (P+i)=w i) (s : ℕ) :
    ∑ i ∈ range P, w (s+i)=∑ i ∈ range P, w i := by
  have h := sum_range_add w P s
  rw [add_comm P,sum_range_add] at h
  simp only [hp] at h
  exact add_left_cancel (h.trans (add_comm _ _))

theorem rsv_chop {w : ℕ → ℂ} {P : ℕ}
    (hz : ∀ s, ∑ i ∈ range P,w (s+i)=0) (n : ℕ) :
    ∑ i ∈ range n,w i=∑ i ∈ range (n%P),w i := by
  have h (j r : ℕ) : ∑ i ∈ range (r+P*j),w i=∑ i ∈ range r,w i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←add_assoc,sum_range_add,hz,add_zero,ih]
  simpa only [Nat.mod_add_div] using h (n/P) (n%P)

theorem rsv_square {M : ℕ} [NeZero M] (c n : ℕ) :
    RSESum M c n=∑ i ∈ range n, ∑ j ∈ range n, RSEWave M c (i+j) := by
  unfold RSESum
  rw [Fintype.sum_prod_type]
  simp only [←Fin.sum_univ_eq_sum_range]

theorem rsv_tail {M P : ℕ} [NeZero M] (c n : ℕ)
    (hz : ∀ s, ∑ i ∈ range P,RSEWave M c (s+i)=0) :
    RSESum M c n=RSESum M c (n%P) := by
  rw [rsv_square,rsv_square]
  let w := RSEWave M c
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range (n%P),w (i+j) := by
      apply sum_congr rfl
      intro i _
      apply rsv_chop (w:=fun j => w (i+j))
      intro s
      simp only [←add_assoc]
      exact hz _
    _ = _ := by
      rw [sum_comm,sum_comm (s:=range (n%P)) (t:=range (n%P))]
      apply sum_congr rfl
      intro j _
      apply rsv_chop (w:=fun i => w (i+j))
      intro s
      simp only [add_right_comm s _ j]
      exact hz _

theorem rsv_nonzero {M n B c : ℕ} [NeZero M] (hn : 0< n)
    (ho : 0< orderOf (3:ZMod M)) (hc : c.Coprime M)
    (hb : RSEBias M c n B) (hbig : B^2*M< n^2) :
    ¬ ∀ s, ∑ i ∈ range (orderOf (3:ZMod M)), RSEWave M c (s+i)=0 := by
  intro hz
  let P := orderOf (3:ZMod M)
  let t := n%P
  have ht : t≤ P := (Nat.mod_lt n ho).le
  have h1 := rsv_tail c n hz
  unfold RSEBias at hb
  rw [h1] at hb
  have h2 : (n:ℝ)^2≤ (B:ℝ)*‖RSESum M c t‖ := hb
  have hh : ‖RSESum M c t‖^2≤ (t:ℝ)^2*M := by
    let X := fun i : Fin t => (1:ZMod M)*3^i.val
    let Y := fun i : Fin t => (c:ZMod M)*3^i.val
    have hw : RSESum M c t=∑ i, revSum X (Y i) := by
      unfold RSESum
      rw [Fintype.sum_prod_type]
      simp only [RSEWave,X,Y,revSum,one_mul,pow_add,mul_assoc]
    have hh := rse_bilinear (rse_project (by decide : 0<1) ht (M:=M) (by simp) 1 isUnit_one)
      (rse_project (by decide : 0<1) ht (M:=M) (by simp) c ((ZMod.isUnit_iff_coprime _ _).mpr hc))
    rw [Fintype.card_fin,←hw] at hh
    simpa only [Nat.cast_one,one_pow,mul_one] using hh
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow] at h3
  have h4 : (t:ℝ)^2≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mod_le n P) _
  have h5 : (B:ℝ)^2*M< (n:ℝ)^2 := by exact_mod_cast hbig
  have h6 := mul_lt_mul_of_pos_right h5 (by positivity : 0< (n:ℝ)^2)
  nlinarith only [h3,h6,mul_le_mul_of_nonneg_left hh (sq_nonneg (B:ℝ)),
    mul_le_mul_of_nonneg_right h4 (by positivity : 0≤ (B:ℝ)^2*M)]

theorem rsv_circle {M : ℕ} [NeZero M] {y z : ZMod M}
    (hy : IsUnit y) (hz : z≠0) (h2 : z^2=0) :
    ∑ r ∈ range M,ZMod.stdAddChar (y*(1+z)^r)=0 := by
  have hlin (r : ℕ) : (1+z)^r=1+(r:ZMod M)*z := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      linear_combination (norm := ring) (r:ZMod M)*h2
  let a := ZMod.stdAddChar (y*z)
  have hn : a≠1 := by
    intro h
    have he : y*z=y*0 := by
      rw [mul_zero]
      apply ZMod.injective_stdAddChar
      rwa [AddChar.map_zero_eq_one]
    exact hz (hy.mul_right_inj.mp he)
  have ha : a^M=1 := by
    unfold a
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have hs : ∑ r ∈ range M,a^r=0 := by
    have hf := geom_sum_mul a M
    rw [ha,sub_self] at hf
    exact (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hn)
  have h (r : ℕ) : ZMod.stdAddChar (y*(1+z)^r)=ZMod.stdAddChar y*a^r := by
    unfold a
    rw [hlin,mul_add,mul_one,mul_left_comm y,←nsmul_eq_mul,AddChar.map_add_eq_mul,
      AddChar.map_nsmul_eq_pow]
  simp_rw [h]
  rw [←mul_sum,hs,mul_zero]

theorem rsv_zero {M c k : ℕ} [NeZero M] (h3 : Nat.Coprime 3 M) (hc : c.Coprime M)
    (h2 : M ∣ (3^k-1)^2) (hd : ¬M ∣ 3^k-1) :
    ∀ s, ∑ i ∈ range (orderOf (3:ZMod M)),RSEWave M c (s+i)=0 := by
  let z : ZMod M := ↑((3:ℕ)^k-1)
  let P := orderOf (3:ZMod M)
  let w : ℕ → ℂ := fun i => RSEWave M c i
  have hz : z≠0 := fun he => hd ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hs : z^2=0 := by
    unfold z
    rw [←Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h2
  have hk : (3:ZMod M)^k=1+z := by
    unfold z
    rw [Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    ring
  have hp (i : ℕ) : w (P+i)=w i := by
    unfold w RSEWave P
    rw [pow_add,pow_orderOf_eq_one,one_mul]
  have hq (i : ℕ) : ∑ j ∈ range M,w (k*j+i)=0 := by
    have hunit : IsUnit (3:ZMod M) := by
      simpa using (ZMod.isUnit_iff_coprime 3 M).mpr h3
    have hu := ((ZMod.isUnit_iff_coprime c M).mpr hc).mul (hunit.pow i)
    convert rsv_circle hu hz hs using 1
    apply sum_congr rfl
    intro j _
    unfold w RSEWave
    rw [pow_add,pow_mul,hk]
    congr 1
    ring
  intro s
  change ∑ i ∈ range P,w (s+i)=0
  rw [rsv_shift (w:=w) hp s]
  have h0 : ∑ i ∈ range P, ∑ j ∈ range M, w (k*j+i)=0 := by simp only [hq,sum_const_zero]
  rw [sum_comm] at h0
  simp_rw [rsv_shift (w:=w) hp] at h0
  rw [sum_const,card_range,nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (NeZero.ne M))

theorem rsv_rigid {M c n B : ℕ} [NeZero M] (hn : 0< n)
    (h3 : Nat.Coprime 3 M) (hc : c.Coprime M) (hb : RSEBias M c n B)
    (hbig : B^2*M< n^2) {k : ℕ} (h2 : M ∣ (3^k-1)^2) :
    M ∣ 3^k-1 := by
  have hu := (ZMod.isUnit_iff_coprime 3 M).mpr h3
  have ho : 0< orderOf (3:ZMod M) := by
    simpa using hu.isOfFinOrder.orderOf_pos
  by_contra hd
  exact rsv_nonzero hn ho hc hb hbig (rsv_zero h3 hc h2 hd)

theorem rsv_lift {p k r : ℕ} (hp : p.Prime)
    (h4 : 4 ∣ 3^k-1) (hd : p ∣ 3^k-1) :
    emultiplicity p (3^(k*r)-1)=emultiplicity p (3^k-1)+emultiplicity p r := by
  have hn : ¬p ∣ 3^k := by
    intro h
    have h1 : 3^k-1+1=(3:ℕ)^k := Nat.sub_add_cancel (one_le_pow₀ (by decide))
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (by rw [h1];exact h))
  rw [pow_mul]
  rcases hp.eq_two_or_odd with he|ho
  · subst p
    rw [←Int.natCast_emultiplicity,←Int.natCast_emultiplicity 2 ((3:ℕ)^k-1),
      ←Int.natCast_emultiplicity 2 r]
    rw [Nat.cast_sub (one_le_pow₀ (one_le_pow₀ (by decide))),
      Nat.cast_sub (one_le_pow₀ (by decide))]
    rw [←Int.natCast_dvd_natCast,Nat.cast_sub (one_le_pow₀ (by decide))] at h4
    rw [←Int.natCast_dvd_natCast] at hn
    push_cast at hn h4 ⊢
    simpa only [one_pow] using Int.two_pow_sub_pow' r h4 hn
  simpa only [one_pow] using Nat.emultiplicity_pow_sub_pow hp (Nat.odd_iff.mpr ho) hd hn r

theorem rsv_descend {M k r : ℕ} (hr : r.Prime) (h4 : 4 ∣ 3^k-1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ 3^k-1) (h : M ∣ 3^(k*r)-1) :
    M ∣ (3^k-1)^2 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  by_cases ha0 : a=0
  · simp [ha0]
  have hd := hs p hp (dvd_trans (dvd_pow_self p ha0) ha)
  have h1 := (pow_dvd_iff_le_emultiplicity.mp (dvd_trans ha h))
  rw [rsv_lift hp h4 hd] at h1
  rw [pow_dvd_iff_le_emultiplicity,sq,emultiplicity_mul hp.prime]
  apply le_trans h1
  apply add_le_add le_rfl
  by_cases hpr : p ∣ r
  · have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    rw [←he]
    exact emultiplicity_le_emultiplicity_of_dvd_right hd
  rw [emultiplicity_eq_zero.mpr hpr]
  exact bot_le

/-- Only the odd support and the modulus 4 are needed for the return. -/
theorem rsv_radical {M c n B k : ℕ} [NeZero M] (hn : 0< n)
    (h3 : Nat.Coprime 3 M) (hc : c.Coprime M) (hb : RSEBias M c n B)
    (hbig : B^2*M< n^2) (h4 : 4 ∣ 3^k-1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ 3^k-1) :
    M ∣ 3^k-1 := by
  have descend (r : ℕ) (hr : 0< r) (hd : M ∣ 3^(k*r)-1) : M ∣ 3^k-1 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases he : r=1
      · simpa only [he,mul_one] using hd
      obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd he
      obtain ⟨j,hj⟩ := hpr
      have hj0 := Nat.pos_of_mul_pos_left (hj ▸ hr : 0< p*j)
      have hjl : j< r := by
        rw [hj]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hj0
      have ht := Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right k j)
      rw [hj,mul_comm p,←mul_assoc] at hd
      apply ih j hjl hj0
      exact rsv_rigid hn h3 hc hb hbig
        (rsv_descend hp (dvd_trans h4 ht) (fun q hq hm => dvd_trans (hs q hq hm) ht) hd)
  have hu := (ZMod.isUnit_iff_coprime 3 M).mpr h3
  have ho : 0< orderOf (3:ZMod M) := by
    simpa using hu.isOfFinOrder.orderOf_pos
  exact descend _ ho ((arc_order _ _).mp (dvd_mul_left _ _))

/-- Without the modulus 4 clause the radical return fails already at M=8. -/
theorem rsv_eight : RSEBias 8 1 9 3 ∧ 3^2*8<9^2 ∧
    (∀ p : ℕ, p.Prime → p ∣ 8 → p ∣ 3^1-1) ∧ ¬(8:ℕ) ∣ 3^1-1 := by
  have h8 (i : ℕ) : 3^i%8=1 ∨ 3^i%8=3 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  have hw (i : ℕ) (_hi : i<2*9) : 2*((1*3^i)%8)≤8 := by
    rw [one_mul];rcases h8 i with h|h <;> omega
  obtain ⟨f,hf,hl,hb⟩ := rse_select hw
  have he : f=1 := by
    by_contra h
    rw [show f=2 by omega,mul_one] at hb
    have hh : RSEBias 4 1 9 3 := by
      unfold RSEBias at hb ⊢
      rw [←rse_reduce (Q:=8) (c:=2) (D:=2) (by decide) (by decide) (by decide)]
      exact hb
    have hc := rsv_rigid (k:=1) (by decide) (by decide) (by decide) hh (by decide) (by decide)
    exact (by decide : ¬(4:ℕ) ∣ 3^1-1) hc
  rw [he,mul_one] at hb
  refine ⟨hb,by decide,?_,by decide⟩
  intro p hp hd
  exact hp.dvd_of_dvd_pow (n:=3) (show p ∣ (3^1-1)^3 from hd)

/-- Only primes whose entire power in F is also in the cofactor are retained. -/
def RSDSupport (F L p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p ∣ F ∧ p^(F.factorization p) ∣ (3^L-1)/F

theorem rsd_keep {F L D M k : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (he : D*M=F^2) (hm : M ∣ 3^L-1) (hk : 4 ∣ 3^k-1)
    (hd : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ 3^k-1 ∨ ¬p ∣ F)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^k-1) :
    ∀ p : ℕ, p.Prime → p ∣ M → p ∣ 3^k-1 := by
  intro p hp hpm
  have hpf : p ∣ F := hp.dvd_of_dvd_pow (n:=2)
    (by rw [←he];exact dvd_mul_of_dvd_right hpm D)
  by_cases h2 : p=2
  · exact dvd_trans (by rw [h2];decide : p ∣ 4) hk
  by_cases hpd : p ∣ D
  · exact (hd p hp hpd).resolve_right (not_not.mpr hpf)
  apply hr p
  refine ⟨hp,h2,hpf,?_⟩
  have hv : F ∣ D*((3^L-1)/F) := by
    apply Nat.dvd_of_mul_dvd_mul_left hf
    rw [←sq,←he,mul_left_comm F D,Nat.mul_div_cancel' hs]
    exact mul_dvd_mul_left _ hm
  exact ((hp.coprime_iff_not_dvd.mpr hpd).pow_left _).dvd_of_dvd_mul_left
    (dvd_trans (Nat.ordProj_dvd _ _) hv)

theorem rsd_phase {F L n A B c k H : ℕ} [NeZero (F^2)]
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hn : 0< n) (hab : F=A*B) (hbc : B^2 ∣ c)
    (hb : RSEBias (F^2) c n H) (hbig : H^2*A^2< n^2)
    (hk : 4 ∣ 3^k-1)
    (hd : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ 3^k-1 ∨ ¬p ∣ F)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^k-1) :
    F^2 ∣ c*(3^k-1) := by
  let D := Nat.gcd (F^2) c
  let M := F^2/D
  let z := c/D
  have hD : 0< D := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hM : 0< M := Nat.div_pos (Nat.le_of_dvd (by positivity)
    (Nat.gcd_dvd_left _ _)) hD
  have : NeZero M := ⟨hM.ne'⟩
  have he : D*M=F^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hz : D*z=c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : z.Coprime M := (Nat.coprime_div_gcd_div_gcd hD).symm
  have h3 : Nat.Coprime 3 F := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have := dvd_trans h hs
    have h0 := dvd_pow_self 3 hl.ne'
    have h1 : 0< (3:ℕ)^L := by positivity
    omega
  have hm : M ∣ F^2 := by rw [←he];exact dvd_mul_left _ _
  have h3m := (h3.pow_right 2).of_dvd_right hm
  have hB : 0< B := Nat.pos_of_dvd_of_pos (by rw [hab];exact dvd_mul_left _ _) hf
  have hB' : B^2 ∣ D := Nat.dvd_gcd (pow_dvd_pow_of_dvd
    (by rw [hab];exact dvd_mul_left _ _) _) hbc
  have ha : M≤ A^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0< B^2)
    calc
      _ ≤ D*M := Nat.mul_le_mul_right _ (Nat.le_of_dvd hD hB')
      _ = _ := by rw [he,hab,mul_pow,mul_comm]
  have hlarge := lt_of_le_of_lt (Nat.mul_le_mul_left _ ha) hbig
  unfold RSEBias at hb
  rw [rse_reduce hD he.symm hz.symm] at hb
  have hm' := rsv_rigid hn h3m hcop hb hlarge
    (dvd_trans hm (pow_dvd_pow_of_dvd hs 2))
  have h1 := rsd_keep hf hs he hm' hk
    (fun p hp hpD => hd p hp (dvd_trans hpD (Nat.gcd_dvd_right _ _))) hr
  have h2 := rsv_radical hn h3m hcop hb hlarge hk h1
  rw [←he]
  exact mul_dvd_mul (Nat.gcd_dvd_right _ _) h2

theorem rsd_factor {r s e k f : ℕ} (hf : 0< f) (hf' : f≤2)
    (hk : 2*(r*e) ∣ k) (hs : s*e ∣ k) :
    f*((3^(r*e)-1)*(3^(s*e)-1)) ∣ (3^k-1)^2 := by
  have h2 : f ∣ 2 := by
    rcases (show f=1 ∨ f=2 by omega) with h|h <;> simp [h]
  have he : 2 ∣ 3^(r*e)+1 := by
    have h0 : 3^(r*e)%2=1 := by rw [Nat.pow_mod];simp
    omega
  have hd : f*(3^(r*e)-1) ∣ 3^k-1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 3 hk)
    rw [mul_comm 2,pow_mul 3 (r*e) 2,show (3^(r*e))^2-1=(3^(r*e)+1)*(3^(r*e)-1) by
      have h0 : 1≤ (3:ℕ)^(r*e) := one_le_pow₀ (by decide)
      have h1 := Nat.sub_add_cancel h0
      nlinarith only [h1,congrArg (fun z : ℕ => z*(3^(r*e)+1)) h1,h0,
        Nat.sub_add_cancel (one_le_pow₀ h0 : 1≤ (3^(r*e):ℕ)^2)]]
    exact mul_dvd_mul_right (dvd_trans h2 he) _
  rw [←mul_assoc,sq]
  exact mul_dvd_mul hd (Nat.pow_sub_one_dvd_pow_sub_one 3 hs)

theorem rsd_unit {F L K : ℕ} (hl : 0< L) (hs : F ∣ 3^L-1)
    (hk : K.Coprime F) (i : ℕ) :
    Nat.Coprime (K*3^i) F := by
  have h3 : Nat.Coprime 3 F := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have := dvd_trans h hs
    have h0 := dvd_pow_self 3 hl.ne'
    have h1 : 0< (3:ℕ)^L := by positivity
    omega
  exact hk.mul_left (h3.pow_left i)

theorem rsd_cube {F L n A B K i k c : ℕ} [NeZero (F^2)]
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hu : K.Coprime F)
    (hn : 0< n) (hab : F=A*B) (hbc : B^2 ∣ c)
    (hb : RSEBias (F^2) (K*3^i*c) n 5184) (hbig : 5184^2*A^2< n^2)
    (hk : 4 ∣ 3^k-1) (hc : c ∣ (3^k-1)^2)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^k-1) :
    F^2 ∣ (3^k-1)^3 := by
  have h := rsd_unit hl hs hu i
  have hd (p : ℕ) (hp : p.Prime) (hd : p ∣ K*3^i*c) : p ∣ 3^k-1 ∨ ¬p ∣ F := by
    rcases hp.dvd_mul.mp hd with h0|h0
    · exact .inr (fun h1 => hp.ne_one (Nat.eq_one_of_dvd_coprimes h h0 h1))
    exact .inl (hp.dvd_of_dvd_pow (dvd_trans h0 hc))
  have h1 := rsd_phase hf hl hs hn hab (dvd_mul_of_dvd_right hbc (K*3^i)) hb hbig hk hd hr
  rw [mul_assoc] at h1
  have h2 := (h.pow_right 2).symm.dvd_of_dvd_mul_left h1
  exact dvd_trans h2 (by rw [show (3^k-1)^3=(3^k-1)^2*(3^k-1) by ring];exact mul_dvd_mul_right hc _)

/-- Twice in the same direction. The auxiliary lag depends only on the small period
and on the return of the retained odd primes. -/
theorem rsd_shift {F L n A B K e w : ℕ}
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hu : K.Coprime F)
    (hn : 0< n) (hab : F=A*B) (hb : B ∣ 3^e-1)
    (he : 1492992*e≤ n) (ha : 5184*A< n)
    (hv : ∀ i<2*n,2*((K*3^i)%(F^2))≤ F^2)
    (hw : 0< w) (hew : e ∣ w)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^w-1) :
    ∃ k : ℕ, 0< k ∧ k≤373248*w ∧ F^2 ∣ (3^k-1)^3 := by
  have : NeZero (F^2) := ⟨by positivity⟩
  obtain ⟨f,hf0,hf2,h0⟩ := rse_select hv
  obtain ⟨r,i,hr0,hr',h1⟩ := rse_diff (J:=36) (d:=e) hn (by decide) (by decide) h0 (by omega)
  obtain ⟨s,j,hs0,hs',h2⟩ := rse_diff (J:=5184) (d:=e) hn (by decide) (by decide) h1 he
  let k := 2*(r*s)*w
  have hkr : 2*(r*e) ∣ k := by
    rw [← mul_assoc]
    exact dvd_trans (mul_dvd_mul_left _ hew) (by unfold k;rw [show 2*(r*s)*w=2*r*w*s by ring];exact dvd_mul_right _ _)
  have hks : s*e ∣ k := by
    exact dvd_trans (mul_dvd_mul_left s hew) (by unfold k;rw [show 2*(r*s)*w=s*w*(2*r) by ring];exact dvd_mul_right _ _)
  have h4 : 4 ∣ 3^k-1 := dvd_trans (by decide : 4 ∣ 3^2-1)
    (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_trans (dvd_mul_right 2 _) hkr))
  have hkr' : w ∣ k := dvd_mul_left _ _
  have hl' : k≤373248*w :=
    Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr'.le hs'.le))
  refine ⟨k,by unfold k;positivity,hl',?_⟩
  let c := f*((3^(r*e)-1)*(3^(s*e)-1))
  have hbc : B^2 ∣ c := by
    apply dvd_mul_of_dvd_right
    rw [sq]
    exact mul_dvd_mul (dvd_trans hb (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _)))
      (dvd_trans hb (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _)))
  have hbig := Nat.pow_lt_pow_left ha (by decide : (2:ℕ)≠0)
  rw [mul_pow] at hbig
  apply rsd_cube (i:=i+j) hf hl hs hu hn hab hbc _ hbig h4 (rsd_factor hf0 hf2 hkr hks)
    (fun p hp => dvd_trans (hr p hp) (Nat.pow_sub_one_dvd_pow_sub_one 3 hkr'))
  unfold c
  rw [pow_add,show K*(3^i*3^j)*(f*((3^(r*e)-1)*(3^(s*e)-1)))=
     f*K*3^i*(3^(r*e)-1)*3^j*(3^(s*e)-1) by ring]
  exact h2

open Finset

noncomputable def RSDRad (F L : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ F.primeFactors.filter (RSDSupport F L), p

theorem rsd_rad {F L g : ℕ} (hf : 0< F) (hg : 0< g)
    (he : Nat.gcd F ((3^L-1)/F) ∣ 4*g) :
    RSDRad F L ∣ F ∧ RSDRad F L ∣ ∏ p ∈ g.primeFactors,p ∧
    (∀ p, RSDSupport F L p → p ∣ RSDRad F L) := by
  classical
  let S := F.primeFactors.filter (RSDSupport F L)
  have h1 : S ⊆ F.primeFactors := filter_subset _ _
  have h2 : S ⊆ g.primeFactors := by
    intro p hp
    obtain ⟨_,h⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp2,hpf,hpd⟩ := h
    rw [Nat.mem_primeFactors_of_ne_zero hg.ne']
    refine ⟨hpr,?_⟩
    have ha := (Nat.Prime.factorization_pos_of_dvd hpr hf.ne' hpf).ne'
    have h3 := dvd_trans (Nat.dvd_gcd hpf (dvd_trans (dvd_pow_self p ha) hpd)) he
    refine (hpr.dvd_mul.mp h3).resolve_left ?_
    intro h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp
      (hpr.dvd_of_dvd_pow (n:=2) h4))
  refine ⟨dvd_trans (prod_dvd_prod_of_subset _ _ _ h1) (Nat.prod_primeFactors_dvd F),
    prod_dvd_prod_of_subset _ _ _ h2,?_⟩
  intro p hp
  exact dvd_prod_of_mem (fun z : ℕ => z)
    (show p ∈ S from mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hf.ne').mpr
      ⟨hp.1,hp.2.2.1⟩,hp⟩)

open Finset
open scoped ComplexConjugate

theorem rsp_select {Q n : ℕ} [NeZero Q] (X : ℕ → ZMod Q)
    (h : ∀ i< n,2*(X i).val≤ Q) :
    ∃ f : ℕ, 0< f ∧ f≤2 ∧
      (n:ℝ)≤3*‖∑ i : Fin n,ZMod.stdAddChar ((f:ZMod Q)*X i.val)‖ := by
  let Y := fun i : Fin n => X i.val
  have ha (i : Fin n) : 0≤ (1*ZMod.stdAddChar (Y i)).im := by
    rw [one_mul];exact rse_sine _ (h _ i.isLt)
  have hl := cube_frequency Y 1 norm_one ha
  rw [Fintype.card_fin] at hl
  rcases hl with hh|hh
  · exact ⟨1,by decide,by decide,by simpa [revSum,Y] using hh⟩
  exact ⟨2,by decide,by decide,by simpa [revSum,Y] using hh⟩

theorem rsp_pair {n : ℕ} (hn : 864≤ n) (Z : ℕ → ℂ) (hz : ∀ j, ‖Z j‖=1)
    (hb : (n:ℝ)≤3*‖∑ i : Fin n,Z i.val‖) :
    ∃ a b : ℕ, a<36 ∧ b< a ∧
      (n:ℝ)≤36*‖∑ i : Fin n, Z (i.val+a)*conj (Z (i.val+b))‖ := by
  let S := ∑ i : Fin n,Z i.val
  let U := fun a => ∑ i : Fin n,Z (i.val+a)
  have h1 : ‖(36:ℂ)*S-∑ a ∈ range 36,U a‖≤36*(2*36:ℝ) := by
    have he : (36:ℂ)*S=∑ _a ∈ range 36,S := by rw [sum_const,card_range,nsmul_eq_mul];norm_num
    rw [he,←sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _a ∈ range 36,(2*36:ℝ) := by
        apply sum_le_sum
        intro a ha
        apply le_trans (rse_window Z hz a n)
        have h : (a:ℝ)≤36 := by exact_mod_cast (mem_range.mp ha).le
        linarith only [h]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];norm_num
  have h2 : 36*‖S‖≤36*(2*36:ℝ)+‖∑ a ∈ range 36,U a‖ := by
    have hu := norm_add_le ((36:ℂ)*S-∑ a ∈ range 36,U a) (∑ a ∈ range 36,U a)
    rw [sub_add_cancel,norm_mul] at hu
    norm_num at hu
    linarith only [hu,h1]
  let W := fun i : Fin n => fun a : ℕ => Z (i.val+a)
  have h3 : 3*((36:ℕ):ℝ)*Fintype.card (Fin n)≤4*((3:ℕ):ℝ)*‖∑ a ∈ range 36, ∑ i,W i a‖ := by
    rw [Fintype.card_fin]
    norm_num
    change 108*(n:ℝ)≤12*‖∑ a ∈ range 36,U a‖
    change (n:ℝ)≤3*‖S‖ at hb
    have h4 : (864:ℝ)≤n := by exact_mod_cast hn
    linarith only [h2,hb,h4]
  obtain ⟨a,b,ha,hb',hne,hh⟩ := rse_large_pair (by decide : 0<3) (by decide : 36=4*(3:ℕ)^2)
    (by rw [Fintype.card_fin];omega) W (fun _ _ => hz _) h3
  rw [Fintype.card_fin] at hh
  norm_num at hh
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨b,a,hb',h,?_⟩
    have he : (∑ i,W i b*conj (W i a))=conj (∑ i,W i a*conj (W i b)) := by
      simp only [map_sum,map_mul,starRingEnd_self_apply,mul_comm]
    change (n:ℝ)≤36*‖∑ i,W i b*conj (W i a)‖
    rw [he,RCLike.norm_conj];exact hh
  exact ⟨a,b,ha,h,hh⟩

theorem rsp_linear {R : Type} [CommRing R] (z : R) (hz : z^3=0) (m : ℕ) :
    (1+z)^m*z=z+(m:R)*z^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,Nat.cast_succ]
    linear_combination (norm := ring) (m:R)*hz

theorem rsp_delta {R : Type} [CommRing R] (z : R) (hz : z^3=0)
    (a b j : ℕ) (hb : b≤ a) :
    (1+z)^(j+1+a)-(1+z)^(j+1+b)=
      ((1+z)^(j+a)-(1+z)^(j+b))+((a-b:ℕ):R)*z^2 := by
  rw [add_right_comm j 1 a,add_right_comm j 1 b,pow_succ,pow_succ,Nat.cast_sub hb]
  have ha := rsp_linear z hz (j+a)
  have hb' := rsp_linear z hz (j+b)
  rw [Nat.cast_add] at ha hb'
  linear_combination (norm := ring) ha-hb'

theorem rsp_geometric {n : ℕ} (Z : ℕ → ℂ) (hz : ∀ j, ‖Z j‖=1) (u : ℂ)
    (hs : ∀ j, Z (j+1)=Z j*u) (hb : (n:ℝ)≤36*‖∑ i : Fin n,Z i.val‖) :
    (n:ℝ)*‖u-1‖≤72 := by
  have h := rse_window Z hz 1 n
  simp_rw [hs,←sum_mul] at h
  let S := ∑ i : Fin n,Z i.val
  change ‖S-S*u‖≤2*((1:ℕ):ℝ) at h
  rw [norm_sub_rev,←mul_sub_one,norm_mul,Nat.cast_one,mul_one] at h
  change (n:ℝ)≤36*‖S‖ at hb
  linarith only [h,mul_le_mul_of_nonneg_right hb (norm_nonneg (u-1))]

theorem rsp_row {M n : ℕ} [NeZero M] (hn : 864≤ n) (z C : ZMod M)
    (hz : z^3=0) (hw : ∀ i< n,2*(C*(1+z)^i).val≤ M) :
    ∃ a : ℕ, 0< a ∧ a≤72 ∧
      (n:ℝ)*‖ZMod.stdAddChar (C*z^2)^a-1‖≤72 := by
  obtain ⟨f,hf,hf',h⟩ := rsp_select (fun i => C*(1+z)^i) hw
  let Z := fun i : ℕ => ZMod.stdAddChar ((f:ZMod M)*(C*(1+z)^i))
  have hnz (i : ℕ) : ‖Z i‖=1 := cb_norm _
  obtain ⟨a,b,ha,hb,hc⟩ := rsp_pair hn Z hnz h
  refine ⟨f*(a-b),Nat.mul_pos hf (Nat.sub_pos_of_lt hb),
    Nat.mul_le_mul hf' (by omega : a-b≤36),?_⟩
  let Y := fun i : ℕ => Z (i+a)*conj (Z (i+b))
  apply rsp_geometric Y (fun j => by unfold Y;rw [norm_mul,RCLike.norm_conj,hnz,hnz,one_mul]) _ _ hc
  intro j
  have he (u : ℕ) : Y u=ZMod.stdAddChar
      ((f:ZMod M)*C*((1+z)^(u+a)-(1+z)^(u+b))) := by
    unfold Y Z
    rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he,he,←AddChar.map_nsmul_eq_pow,←AddChar.map_add_eq_mul,nsmul_eq_mul,
    rsp_delta z hz a b j hb.le,Nat.cast_mul]
  congr 1
  ring

theorem rsp_band {M n k c i : ℕ} [NeZero M] (hn : 864≤ n)
    (hm : M ∣ (3^k-1)^3)
    (h : ∀ j< n,2*((c*3^(i+k*j))%M)≤ M) :
    ∃ a : ℕ, 0< a ∧ a≤72 ∧
      (n:ℝ)*‖RSEWave M (c*(3^k-1)^2) i ^ a-1‖≤72 := by
  let z : ZMod M := ↑((3:ℕ)^k-1)
  let C : ZMod M := c*3^i
  have hz : z^3=0 := by
    unfold z
    rw [←Nat.cast_pow];exact (ZMod.natCast_eq_zero_iff _ _).mpr hm
  have hk : (3:ZMod M)^k=1+z := by
    unfold z
    rw [Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    ring
  have hw (j : ℕ) (hj : j< n) : 2*(C*(1+z)^j).val≤ M := by
    have he : C*(1+z)^j=↑(c*3^(i+k*j):ℕ) := by
      unfold C
      rw [←hk,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul,Nat.cast_ofNat]
      ring
    rw [he,ZMod.val_natCast];exact h j hj
  have he : RSEWave M (c*(3^k-1)^2) i=ZMod.stdAddChar (C*z^2) := by
    unfold RSEWave C z
    rw [Nat.cast_mul,Nat.cast_pow]
    congr 1
    ring
  rw [he]
  exact rsp_row hn z C hz hw

theorem rsp_upper {z : ℂ} (hz : ‖z‖=1) (a : ℕ) :
    ‖z^a-1‖≤ (a:ℝ)*‖z-1‖ := by
  have hs : ‖∑ i ∈ range a,z^i‖≤ (a:ℝ) := by
    apply le_trans (norm_sum_le _ _)
    simp [norm_pow,hz]
  rw [←geom_sum_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem rsp_lower {z : ℂ} (hz : ‖z‖=1) {a : ℕ} (ha : (a:ℝ)*‖z-1‖≤1/4) :
    3*(a:ℝ)*‖z-1‖≤4*‖z^a-1‖ := by
  have hs : 3*(a:ℝ)≤4*‖∑ i ∈ range a,z^i‖ := by
    have h : ‖(a:ℂ)-∑ i ∈ range a,z^i‖≤ (a:ℝ)*(1/4) := by
      rw [show (a:ℂ)=∑ _i ∈ range a,(1:ℂ) by simp,←sum_sub_distrib]
      apply le_trans (norm_sum_le _ _)
      calc
        _ ≤ ∑ _i ∈ range a,(1/4:ℝ) := by
          apply sum_le_sum
          intro i hi
          rw [norm_sub_rev]
          apply le_trans (rsp_upper hz i)
          have hh : (i:ℝ)≤ a := by exact_mod_cast (mem_range.mp hi).le
          exact le_trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) ha
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
    have h0 := norm_add_le ((a:ℂ)-∑ i ∈ range a,z^i) (∑ i ∈ range a,z^i)
    rw [sub_add_cancel,Complex.norm_natCast] at h0
    linarith
  rw [←geom_sum_mul,norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem rsp_compare {z : ℂ} (hz : ‖z‖=1) {a b : ℕ} (hb : b≤72)
    (ha : 65536*‖z^a-1‖≤72) :
    2*(b:ℝ)*‖z^a-1‖≤ (a:ℝ)*‖(z^3)^b-1‖ := by
  have hu : (↑(3*b:ℕ):ℝ)*‖z^a-1‖≤1/4 := by
    have hb' : (↑(3*b:ℕ):ℝ)≤216 := by exact_mod_cast (by omega : 3*b≤216)
    linarith only [ha,mul_le_mul_of_nonneg_right hb' (norm_nonneg (z^a-1))]
  have h1 := rsp_lower (z:=z^a) (by rw [norm_pow,hz,one_pow]) hu
  have h2 := rsp_upper (z:=(z^3)^b) (by simp only [norm_pow,hz,one_pow]) a
  rw [show ((z^3)^b)^a=(z^a)^(3*b) by simp only [←pow_mul];congr 1;ring] at h2
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (norm_nonneg (z^a-1))]

theorem rsp_expand {U : ℕ → ℂ} (hu : ∀ i, ‖U i‖=1) (hs : ∀ i, U (i+1)=(U i)^3)
    (t : ℕ) (hw : ∀ i≤ t, ∃ b : ℕ,0< b ∧ b≤72 ∧ 65536*‖U i^b-1‖≤72)
    {a : ℕ} (ha : 65536*‖U 0^a-1‖≤72) (ha0 : a≠0) :
    65536*2^t*‖U 0^a-1‖≤72*(a:ℝ) := by
  induction t generalizing U a with
  | zero =>
    have h : (1:ℝ)≤ a := by exact_mod_cast (by omega : 1≤ a)
    rw [pow_zero,mul_one]
    linarith
  | succ t ih =>
    obtain ⟨b,hb,hb',hv⟩ := hw 1 (by omega)
    have h1 := ih (U:=fun i => U (i+1)) (fun i => hu _) (fun i => hs _) (fun i hi =>
      hw (i+1) (by omega)) hv hb.ne'
    have h2 := rsp_compare (hu 0) hb' ha
    rw [←hs] at h2
    apply le_of_mul_le_mul_left _ (show 0< (b:ℝ) by positivity)
    rw [pow_succ]
    change 65536*2^t*‖U 1^b-1‖≤72*(b:ℝ) at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤65536*2^t)]

theorem rsp_force {M t : ℕ} [NeZero M] (hM : M≤2^t) (x : ZMod M)
    (hw : ∀ i≤ t,∃ b : ℕ,0< b ∧ b≤72 ∧
      65536*‖ZMod.stdAddChar (x*3^i)^b-1‖≤72) :
    ∃ a : ℕ, 0< a ∧ a≤72 ∧ (a:ZMod M)*x=0 := by
  let U := fun i : ℕ => ZMod.stdAddChar (x*3^i)
  have hu (i : ℕ) : ‖U i‖=1 := cb_norm _
  have hs (i : ℕ) : U (i+1)=(U i)^3 := by
    unfold U
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_ofNat,pow_succ]
    congr 1
    ring
  obtain ⟨a,ha,ha',h⟩ := hw 0 (by omega)
  refine ⟨a,ha,ha',?_⟩
  have h1 := rsp_expand hu hs t hw h ha.ne'
  have h2 : (M:ℝ)*‖U 0^a-1‖≤1/4 := by
    have hx : (M:ℝ)≤2^t := by exact_mod_cast hM
    have hy : (a:ℝ)≤72 := by exact_mod_cast ha'
    linarith only [h1,hy,mul_le_mul_of_nonneg_right hx (norm_nonneg (U 0^a-1))]
  have h3 : (U 0^a)^M=1 := by
    unfold U
    rw [←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have h4 := rsp_lower (z:=U 0^a) (by rw [norm_pow,hu,one_pow]) h2
  rw [h3,sub_self,norm_zero,mul_zero] at h4
  have hz : U 0^a=1 := by
    by_contra hh
    have h0 := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
    have hm := NeZero.pos M
    exact (not_lt_of_ge h4) (by positivity)
  unfold U at hz
  rw [pow_zero,mul_one,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
    ←(ZMod.stdAddChar (N:=M)).map_zero_eq_one] at hz
  exact ZMod.injective_stdAddChar hz

/-- A row may choose its own small frequency. Adjacent rows force exact agreement. -/
theorem rsp_grid {M k c t : ℕ} [NeZero M] (hM : M≤2^t) (hm : M ∣ (3^k-1)^3)
    (hc : c.Coprime M)
    (h : ∀ i≤ t,∀ j<65536,2*((c*3^(i+k*j))%M)≤ M) :
    ∃ a : ℕ,0< a ∧ a≤72 ∧ M ∣ a*(3^k-1)^2 := by
  have hw (i : ℕ) (hi : i≤ t) := rsp_band (by decide : 864≤65536) hm (h i hi)
  simp only [RSEWave,Nat.cast_ofNat] at hw
  obtain ⟨a,ha,ha',hx⟩ := rsp_force hM (↑(c*(3^k-1)^2:ℕ)) hw
  refine ⟨a,ha,ha',hc.symm.dvd_of_dvd_mul_left ?_⟩
  rw [mul_left_comm]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_mul];exact hx

theorem rsp_period {F a k L : ℕ} (hf : 0< F) (ha : 0< a) (hk : 0< k)
    (ho : L≤ orderOf (3:ZMod F)) (hd : F ∣ a*(3^k-1)) :
    L≤ a*k := by
  have : NeZero F := ⟨hf.ne'⟩
  let M := 3^k-1
  have hM : 0< M := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hk.ne')
  have : NeZero M := ⟨hM.ne'⟩
  have he : (3:ZMod M)^k=1 := by
    have h0 := (ZMod.natCast_eq_zero_iff M M).mpr (dvd_refl _)
    unfold M at h0
    rw [Nat.cast_sub (one_le_pow₀ (by decide))] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  by_contra! h
  let J := univ.filter (fun i : Fin L => (1:ZMod M)*3^i.val=1)
  have hj : J.card≤ a := rse_project ha ho hd 1 isUnit_one 1
  let f : Fin (a+1) → Fin L := fun j => ⟨j.val*k, lt_of_le_of_lt
    (Nat.mul_le_mul_right k (Nat.le_of_lt_succ j.isLt)) h⟩
  have hin (j : Fin (a+1)) (_ : j ∈ univ) : f j ∈ J := by
    simp only [J,mem_filter,mem_univ,true_and,one_mul]
    change (3:ZMod M)^(j.val*k)=1
    rw [mul_comm,pow_mul,he,one_pow]
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (congrArg Fin.val hij))
  have hh := card_le_card_of_injOn f hin hinj.injOn
  rw [card_univ,Fintype.card_fin] at hh
  omega

theorem rsp_short {F k c n L : ℕ} (hf : 0< F) (hk : 0< k)
    (ho : L≤ orderOf (3:ZMod F)) (hm : F^2 ∣ (3^k-1)^3)
    (hc : c.Coprime F) (hM : F^2≤2^n)
    (hv : ∀ i<2*n,2*((c*3^i)%(F^2))≤ F^2) (hn : 65536*k≤ n) :
    L≤72*k := by
  have : NeZero (F^2) := ⟨by positivity⟩
  obtain ⟨a,ha,ha',hd⟩ := rsp_grid hM hm (hc.pow_right 2) (by
    intro i hi j hj
    apply hv
    have hh := Nat.mul_lt_mul_of_pos_left hj hk
    rw [mul_comm k 65536] at hh
    omega)
  have h : F ∣ a*(3^k-1) := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow]
    exact dvd_trans hd (mul_dvd_mul_right (dvd_pow_self _ (by decide)) _)
  exact (rsp_period hf ha hk ho h).trans (Nat.mul_le_mul_right k ha')

theorem rsb_growth {n : ℕ} (hn : 64≤ n) : (9*n)^4≤2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 := Nat.pow_le_pow_left (by omega : 6*(9*(n+1))≤7*(9*n)) 4
    rw [mul_pow 6,mul_pow 7] at h1
    rw [pow_succ 2]
    omega

theorem rsb_axis {F L n A B K e w : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hn : 0< n) (hnl : n≤ L) (hab : F=A*B) (hb : B ∣ 3^e-1)
    (he : 1492992*e≤ n) (ha : 5184*A< n) (hm : F^2≤2^n)
    (hv : ∀ i<2*n,2*((K*3^i)%(F^2))≤ F^2)
    (hw : 0< w) (hew : e ∣ w)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^w-1) :
    n<65536*373248*w := by
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  obtain ⟨k,hk,h1,h2⟩ := rsd_shift hf hl hs hu hn hab hb he ha hv hw hew hr
  by_contra! hx
  have h3 : 65536*k≤ n := by omega
  have h4 := rsp_short hf hk ho.ge h2 hu hm hv h3
  omega

theorem rsb_setup {F L n : ℕ} (hf : 0< F) (hh : 2^76*F< L^2) (hn : n=L/8) :
    256≤ L ∧ F< L^2 ∧ 0< n ∧ n≤ L ∧ L≤9*n ∧ F^2≤2^n ∧
    ∀ A : ℕ, A^2≤8*F → 1492992*A< n := by
  have hl : 512≤ L := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  have h1 : L≤9*n := by omega
  have h2 : F< L^2 := by omega
  refine ⟨by omega,h2,by omega,by omega,h1,?_,?_⟩
  · apply le_trans _ (rsb_growth (by omega : 64≤ n))
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (le_trans h2.le (Nat.pow_le_pow_left h1 2)) 2
  intro A hA
  by_contra! ha
  have h3 := Nat.pow_le_pow_left (by omega : L≤9*1492992*A) 2
  rw [mul_pow] at h3
  omega

theorem rsb_direction {F L A B K e w : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hh : 2^76*F< L^2) (hab : F=A*B) (ha : A^2≤8*F)
    (he : e^2≤8*F) (hb : B ∣ 3^e-1)
    (hv : 256≤ L → F< L^2 → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hw : 0< w) (hew : e ∣ w)
    (hr : ∀ p, RSDSupport F L p → p ∣ 3^w-1) :
    L≤2^38*w := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := rsb_setup hf hh rfl
  have h8 := h7 A ha
  have h9 := rsb_axis hf hl ho hu h3 h4 hab hb (h7 e he).le (by omega) h6
    (hv h1 h2) hw hew hr
  omega

theorem rsb_join {L F A B d e r : ℕ} (hp0 : 0< d) (hp1 : 0< e) (hr : 0< r) (hab : F=A*B)
    (hd : d≤ A) (he : e≤ B) (ht : L ∣ d*e) (hrl : r ∣ L)
    (h1 : ∀ w : ℕ,0< w → d ∣ w → r ∣ w → L≤2^38*w)
    (h2 : ∀ w : ℕ,0< w → e ∣ w → r ∣ w → L≤2^38*w) :
    L^2≤2^76*F*r := by
  obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp (dvd_trans hrl ht)
  have hp : 0< i*j := hij ▸ hr
  have hi0 := Nat.pos_of_mul_pos_right hp
  have hj0 := Nat.pos_of_mul_pos_left hp
  have hde : 0< d*e := Nat.mul_pos hp0 hp1
  have h3 := h1 (d*j) (Nat.mul_pos (Nat.pos_of_mul_pos_right hde) hj0) (dvd_mul_right _ _)
    (by rw [←hij];exact mul_dvd_mul_right hi _)
  have h4 := h2 (i*e) (Nat.mul_pos hi0 (Nat.pos_of_mul_pos_left hde)) (dvd_mul_left _ _)
    (by rw [←hij];exact mul_dvd_mul_left _ hj)
  calc
    _ = L*L := sq _
    _ ≤ (2^38*(d*j))*(2^38*(i*e)) := Nat.mul_le_mul h3 h4
    _ = 2^76*(d*e)*(i*j) := by ring
    _ ≤ 2^76*(A*B)*(i*j) := by gcongr
    _ = _ := by rw [hab,hij]

theorem rsb_bound {F L A B K r : ℕ} (hf : 0< F) (hl : 0< L)
    (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hab : F=A*B) (hc : A.Coprime B) (ha : A^2≤8*F) (hb : B^2≤8*F)
    (hv : 256≤ L → F< L^2 → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hr : 0< r) (hrl : r ∣ L) (hs : ∀ p, RSDSupport F L p → p ∣ 3^r-1) :
    L^2≤2^76*F*r := by
  by_cases hh : 2^76*F< L^2
  · have hF := (arc_order F L).mp (dvd_of_eq ho)
    have hA : A ∣ F := by rw [hab];exact dvd_mul_right _ _
    have hB : B ∣ F := by rw [hab];exact dvd_mul_left _ _
    obtain ⟨hd0,hd,_,hd'⟩ := rsq_order (Nat.pos_of_dvd_of_pos hA hf) hl (dvd_trans hA hF)
    obtain ⟨he0,he,_,he'⟩ := rsq_order (Nat.pos_of_dvd_of_pos hB hf) hl (dvd_trans hB hF)
    have ht : L ∣ orderOf (3:ZMod A)*orderOf (3:ZMod B) := by
      rw [←ho,arc_order,hab]
      exact hc.mul_dvd_of_dvd_of_dvd
        (dvd_trans hd' (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right _ _)))
        (dvd_trans he' (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _)))
    apply rsb_join hd0 he0 hr hab hd he ht hrl
    · intro w hw hdw hrw
      exact rsb_direction hf hl ho hu hh (hab.trans (mul_comm A B)) hb
        ((Nat.pow_le_pow_left hd _).trans ha) hd' hv hw hdw
        (fun p hp => dvd_trans (hs p hp) (Nat.pow_sub_one_dvd_pow_sub_one 3 hrw))
    intro w hw hew hrw
    exact rsb_direction hf hl ho hu hh hab ha ((Nat.pow_le_pow_left he _).trans hb) he' hv hw hew
      (fun p hp => dvd_trans (hs p hp) (Nat.pow_sub_one_dvd_pow_sub_one 3 hrw))
  exact le_trans (le_of_not_gt hh) (Nat.le_mul_of_pos_right _ hr)

/-- The support order, the support itself and the squarefree part of g are
successively weaker versions of the same estimate. -/
theorem rsb_radical {F L A B K g : ℕ} (hf : 0< F) (hl : 0< L)
    (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hab : F=A*B) (hc : A.Coprime B) (ha : A^2≤8*F) (hb : B^2≤8*F)
    (hv : 256≤ L → F< L^2 → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hg : 0< g) (he : Nat.gcd F ((3^L-1)/F) ∣ 4*g) :
    L^2≤2^76*F*orderOf (3:ZMod (RSDRad F L)) ∧
    L^2≤2^76*F*RSDRad F L ∧
    L^2≤2^76*F*∏ p ∈ g.primeFactors,p := by
  obtain ⟨hr,hg',hp⟩ := rsd_rad hf hg he
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  obtain ⟨hr0,hr1,hr2,hr3⟩ := rsq_order (Nat.pos_of_dvd_of_pos hr hf) hl (dvd_trans hr hs)
  have h1 := rsb_bound hf hl ho hu hab hc ha hb hv hr0 hr2
    (fun p h => dvd_trans (hp p h) hr3)
  have h2 := le_trans h1 (Nat.mul_le_mul_left _ hr1)
  have h3 := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd g) hg
  exact ⟨h1,h2,le_trans h2 (Nat.mul_le_mul_left _ (Nat.le_of_dvd h3 hg'))⟩

theorem rsz_length {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    let F := RSFDen (2*(g^2*q)) V
    (2*h)^2≤2^76*F*orderOf (3:ZMod (RSDRad F (2*h))) ∧
    (2*h)^2≤2^76*F*RSDRad F (2*h) ∧
    (2*h)^2≤2^76*F*∏ p ∈ g.primeFactors,p := by
  obtain ⟨hd,ho,he,hx,_⟩ := rsh_candidate hc hL hv
  obtain ⟨A,B,ha,hb,h1,h2⟩ := hd.split
  have hg := (cover_data hc).2.2.2.1
  have hl := period_pos (cover_data hc)
  have hr : 3^(2*h)=(3^h)^2 := by rw [mul_comm 2 h,pow_mul]
  apply rsb_radical hd.pos (by omega) ho (hd.unit.pow_left 2) ha hb h1 (by omega) _ hg he
  intro ht hf
  apply rsq_transfer rfl ht hd.pos hf hx
  · rw [hr]; exact hd.upper
  rw [hr];exact hd.lower

theorem rsz_one {u v q h V : ℕ} (hc : CoverHit u v q 1)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*u+v ∨ V+v=3^h*u) :
    (2*h)^2≤2^76*RSFDen (2*q) V := by
  have hh := (rsz_length hc hL (V:=V) (by simpa only [one_mul] using hv)).2.2
  simpa using hh

/-- Both endpoints and the first two low digits are excluded from the witness. -/
theorem rsz_escape {u v q g h V : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u))
    (hbad : 2^76*RSFDen (2*(g^2*q)) V*orderOf (3:ZMod (RSDRad (RSFDen (2*(g^2*q)) V) (2*h)))< (2*h)^2) :
    ∃ i : ℕ, 2≤ i ∧ i+1<2*h ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2) := by
  have hf : ¬MirrorDigits (2*h) ((g*u)^2) := by
    intro hd
    have hc : CoverHit u v q g := by
      refine ⟨hs,?_⟩
      rw [hL]
      exact (mirror_root_digits hs hL.symm).mp hd
    exact (not_lt_of_ge (rsz_length hc hL hv).1) hbad
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^(2*h) := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0<2*h := by
    by_contra! hn
    rw [show 2*h=0 by omega] at hbad
    norm_num at hbad
  have hx : 2*(g*v)^2+1=2*(g*u)^2+3^(2*h) := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hx).1 2) hf

def RSZSurvives (u v q g : ℕ) : Prop :=
  ∀ h V : ℕ, orderOf (3:ZMod q)=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    let F := RSFDen (2*(g^2*q)) V
    (2*h)^2≤2^76*F*orderOf (3:ZMod (RSDRad F (2*h)))

theorem rsz_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g : ℕ, ¬(CoverHit u v q g ∧ RSHSurvives u v q g ∧ RSZSurvives u v q g) := by
  rw [rsh_reduction]
  constructor
  · exact fun hh u v q g h => hh u v q g ⟨h.1,h.2.1⟩
  intro hh u v q g h
  exact hh u v q g ⟨h.1,h.2,fun _ _ hL hv => (rsz_length h.1 hL hv).1⟩

theorem rsk_growth {F A B e n : ℕ} (hn : 64≤ n) (ha : A≤9*n)
    (he : 8*e≤ n) (hab : F=A*B) (hb : B ∣ 3^e-1) (hp : 0< e) :
    F^2≤2^n := by
  have h0 : 1< (3:ℕ)^e := Nat.one_lt_pow hp.ne' (by decide)
  have h1 : B≤3^e := (Nat.le_of_dvd (by omega : 0<3^e-1) hb).trans (Nat.sub_le _ _)
  have h2 : B^4≤2^n := by
    calc
      _ ≤ ((2^2)^e)^4 := Nat.pow_le_pow_left (h1.trans
        (Nat.pow_le_pow_left (by decide : 3≤ (2:ℕ)^2) e)) _
      _ = (2:ℕ)^(8*e) := by rw [←pow_mul,←pow_mul];ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,show (2:ℕ)*2=4 by decide,hab,mul_pow,sq (2^n)]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left ha _).trans (rsb_growth hn)) h2

theorem rsk_margin {h i F : ℕ} (hh : 512≤2*h) (hf : F^2≤2^(2*h/8)) (hi : i<2*(2*h/8)) :
    8*3^i*F^2<3^h := by
  let n := 2*h/8
  have hn : 64≤ n := by unfold n;omega
  have h2 : 8≤2^n := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤ n by omega)
  have h3 : 8*F^2<3^(2*n) := by
    rw [mul_comm 2 n,pow_mul]
    have h4 : 2^n< (3:ℕ)^n := Nat.pow_lt_pow_left (by decide) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul h2 hf)
      (by rw [←sq];exact Nat.pow_lt_pow_left h4 (by decide))
  calc
    _ = 3^i*(8*F^2) := by ring
    _ < 3^i*3^(2*n) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold n;omega)

theorem rsk_transfer {L h F K X : ℕ} (hl : L=2*h) (hL : 512≤ L)
    (hF : 0< F) (hf : F^2≤2^(L/8)) (hd : ∀ t≤ L,2*(X%3^t)<3^t)
    (hu : K*3^L≤ X*F^2+4*3^h*F^2) (hv : X*F^2≤ K*3^L+4*3^h*F^2) :
    ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2 := by
  subst L
  intro i hi
  have hs : i+(2*h-i)=2*h := by omega
  have hb : 2*((X*3^i)%3^(2*h))<3^(2*h) := by
    rw [← hs,pow_add,mul_comm X,Nat.mul_mod_mul_left,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (hd _ (Nat.sub_le _ _)) (by positivity)
  have hm : 2*3^i*(4*3^h*F^2)<3^(2*h) := by
    rw [show 2*h=h+h by omega,pow_add]
    convert Nat.mul_lt_mul_of_pos_right (rsk_margin hL hf hi) (by positivity : 0<3^h) using 1
    ring
  apply rsq_near (by positivity) hb
  · nlinarith only [Nat.mul_le_mul_left (2*3^i) hu, hm]
  nlinarith only [Nat.mul_le_mul_left (2*3^i) hv, hm]

theorem rsk_axis {F L A B e w K : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hab : F=A*B) (hp : 0< e) (hb : B ∣ 3^e-1)
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hw : 0< w) (hew : e ∣ w) (hr : ∀ p, RSDSupport F L p → p ∣ 3^w-1) :
    L≤46656*A ∨ L≤220150628352*w := by
  by_contra! h
  have ha0 : 0< A := Nat.pos_of_mul_pos_right (by rwa [←hab] : 0< A*B)
  have h1 := Nat.le_of_dvd hw hew
  have h2 : 64≤ L/8 := by omega
  have hm := rsk_growth h2 (by omega : A≤9*(L/8)) (by omega : 8*e≤ L/8) hab hb hp
  have h3 := rsb_axis hf hl ho hu (by omega : 0< L/8) (by omega) hab hb (by omega)
    (by omega) hm (hv (by omega) hm) hw hew hr
  omega

theorem rsk_split {F L A B e g K : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hab : F=A*B) (hp : 0< e) (hb : B ∣ 3^e-1)
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hg : 0< g) (he : Nat.gcd F ((3^L-1)/F) ∣ 4*g) :
    let C := Nat.gcd A (RSDRad F L)
    let w := Nat.lcm e (orderOf (3:ZMod C))
    (L≤46656*A ∨ L≤220150628352*w) ∧ w≤ e*C ∧ C ∣ Nat.gcd A g := by
  intro C w
  obtain ⟨hr,hg',hpr⟩ := rsd_rad hf hg he
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  have hc : C ∣ RSDRad F L := Nat.gcd_dvd_right _ _
  have ht := dvd_trans hc hr
  obtain ⟨hc0,hc1,_,hc2⟩ := rsq_order (Nat.pos_of_dvd_of_pos ht hf) hl (dvd_trans ht hs)
  have hw : 0< w := Nat.lcm_pos hp hc0
  have hew : e ∣ w := Nat.dvd_lcm_left _ _
  have hwc : orderOf (3:ZMod C) ∣ w := Nat.dvd_lcm_right _ _
  refine ⟨rsk_axis hf hl ho hu hab hp hb hv hw hew ?_,?_,Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans hc (dvd_trans hg' (Nat.prod_primeFactors_dvd g)))⟩
  · intro p h
    rcases h.1.dvd_mul.mp (hab ▸ h.2.2.1 : p ∣ A*B) with h1|h1
    · have h2 : p ∣ C := Nat.dvd_gcd h1 (hpr p h)
      exact dvd_trans h2 (dvd_trans hc2 (Nat.pow_sub_one_dvd_pow_sub_one 3 hwc))
    exact dvd_trans h1 (dvd_trans hb (Nat.pow_sub_one_dvd_pow_sub_one 3 hew))
  apply le_trans _ (Nat.mul_le_mul_left e hc1)
  exact Nat.le_of_dvd (Nat.mul_pos hp hc0)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

/-- Every retained prime already returns modulo the common part of F and g. -/
theorem rsk_common {F L K g Z : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hg : 0< g) (he : Nat.gcd F ((3^L-1)/F) ∣ 4*g) (hz : 0< Z) (ht : F ∣ g*Z) :
    L≤46656*Z ∨ L≤220150628352*orderOf (3:ZMod (Nat.gcd F g)) := by
  let B := Nat.gcd F g
  let A := F/B
  have hb : B ∣ F := Nat.gcd_dvd_left _ _
  have hb0 : 0< B := Nat.pos_of_dvd_of_pos hb hf
  have hab : F=A*B := (Nat.div_mul_cancel hb).symm
  have ha : A ∣ Z := by
    have h1 : F ∣ F*Z := dvd_mul_right F Z
    have h2 := Nat.dvd_gcd h1 ht
    rw [Nat.gcd_mul_right] at h2
    exact Nat.dvd_of_mul_dvd_mul_left hb0 (by rw [mul_comm B A,←hab];exact h2)
  obtain ⟨_,hg',hpr⟩ := rsd_rad hf hg he
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  obtain ⟨h0,_,_,hd⟩ := rsq_order hb0 hl (dvd_trans hb hs)
  have hn := rsk_axis hf hl ho hu hab h0 hd hv h0 (dvd_refl _) (by
    intro p hp
    have hp1 := dvd_trans (hpr p hp) (dvd_trans hg' (Nat.prod_primeFactors_dvd g))
    exact dvd_trans (Nat.dvd_gcd hp.2.2.1 hp1) hd)
  exact hn.imp_left fun h => h.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hz ha))

theorem rsk_return {F L K g e : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (hg : 0< g) (he : Nat.gcd F ((3^L-1)/F) ∣ 4*g) (hp : 0< e) :
    L≤46656*(F/Nat.gcd F (3^e-1)) ∨
    L≤220150628352*Nat.lcm e (orderOf (3:ZMod (RSDRad F L))) := by
  obtain ⟨hr,_,hpr⟩ := rsd_rad hf hg he
  have hs := (arc_order F L).mp (dvd_of_eq ho)
  obtain ⟨h0,_,_,hd⟩ := rsq_order (Nat.pos_of_dvd_of_pos hr hf) hl (dvd_trans hr hs)
  have hab : F=F/Nat.gcd F (3^e-1)*Nat.gcd F (3^e-1) :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  exact rsk_axis hf hl ho hu hab hp (Nat.gcd_dvd_right _ _) hv (Nat.lcm_pos hp h0)
    (Nat.dvd_lcm_left _ _) (fun p h => dvd_trans (hpr p h)
      (dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 3 (Nat.dvd_lcm_right _ _))))

theorem rsk_one {F L K e : ℕ}
    (hf : 0< F) (hl : 0< L) (ho : orderOf (3:ZMod F)=L) (hu : K.Coprime F)
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((K*3^i)%(F^2))≤ F^2)
    (he : Nat.gcd F ((3^L-1)/F) ∣ 4*1) (hp : 0< e)
    (hs : 220150628352*e< L) :
    L≤46656*(F/Nat.gcd F (3^e-1)) := by
  have hab : F=F/Nat.gcd F (3^e-1)*Nat.gcd F (3^e-1) :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  refine (rsk_axis hf hl ho hu hab hp (Nat.gcd_dvd_right _ _) hv hp dvd_rfl ?_).resolve_right
    (not_le.mpr hs)
  obtain ⟨_,hg',hpr⟩ := rsd_rad hf (by decide : 0<1) he
  intro p h
  have h1 := dvd_trans (hpr p h) (dvd_trans hg' (Nat.prod_primeFactors_dvd 1))
  exact (h.1.ne_one (Nat.dvd_one.mp h1)).elim

/-- One side returns at half length. The quotient M uses the normalized side d. -/
theorem rsl_half_algebra {d e g T S M x y V : ℕ}
    (hd : 0< d) (hg : 0< g) (het : e<6*d) (hm : T=d*M+1)
    (hS : T^2=S+1) (hs : S=2*g^2*(d*e)) (hs0 : 0< S)
    (h : (g*d+x=y ∧ g*e=y+x ∧ V+y=T*x) ∨ (g*d=y+x ∧ g*e+x=y ∧ V=T*x+y)) :
    0< M ∧ M<4*g ∧ RSFDen S V ∣ g*(4*M) := by
  have h1 : d*M*(T+1)=S := by
    rw [hm] at hS ⊢
    nlinarith only [hS]
  have h2 : M*(T+1)=2*g*(g*e) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [←mul_assoc,h1,hs]
    ring
  have h3 : 0< M := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (by rwa [h1] : 0< d*M*(T+1)))
  have ht : M<4*g := by
    have h4 : d*M^2< d*(4*g)^2 := by
      calc
        _ = M*(d*M) := by ring
        _ ≤ M*(T+1) := Nat.mul_le_mul_left M (by omega)
        _ = 2*g^2*e := by rw [h2];ring
        _ < 2*g^2*(6*d) := Nat.mul_lt_mul_of_pos_left het (by positivity)
        _ ≤ _ := by nlinarith only [Nat.zero_le (d*g^2)]
    by_contra! h5
    exact (not_le.mpr h4) (Nat.mul_le_mul_left d (Nat.pow_le_pow_left h5 2))
  have ht1 : S ∣ 2*g*M*((T+1)*(g*d)) := ⟨2*g^2,by rw [←h1];ring⟩
  have ht2 : S ∣ 2*g*M*(d*M*(g*e)) := by
    refine ⟨M^2,?_⟩
    rw [←h1]
    linear_combination (d*M^2)*h2.symm
  have h4 : S ∣ V*(g*(4*M)) := by
    rw [show V*(g*(4*M))=2*g*M*(2*V) by ring]
    rcases h with ⟨hD,hE,hV⟩|⟨hD,hE,hV⟩
    · have hh : 2*V+(T+1)*(g*d)=d*M*(g*e) := by
        linear_combination 2*hV+(T+1)*hD-(d*M)*hE+(x+y)*hm
      apply (Nat.dvd_add_iff_left ht1).mpr
      rw [←mul_add,hh];exact ht2
    have hh : 2*V+d*M*(g*e)=(T+1)*(g*d) := by
      linear_combination 2*hV-(T+1)*hD+(d*M)*hE+x*hm-y*hm
    apply (Nat.dvd_add_iff_left ht2).mpr
    rw [←mul_add,hh];exact ht1
  obtain ⟨_,hc,hf,hk,_⟩ := rsf_reduce (V:=V) hs0
  refine ⟨h3,ht,hc.symm.dvd_of_dvd_mul_left ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left V hs0)
  rw [hf,←mul_assoc,hk]
  exact h4

theorem rsl_square_power (j : ℕ) : j^2<3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ 3]
    have h := sq_nonneg ((j:ℤ)-1)
    zify at ih ⊢
    nlinarith only [ih,h]

theorem rsl_far {L k d e g : ℕ} (hk : 0< k) (hL : 3*k≤ L)
    (hd : d ∣ 3^k-1) (het : e<6*d) (ht : 3^L=2*(d*e)*g^2+1)
    (hg : 0< g) : 3^(L-2*k)≤12*g^2 ∧ L<12*g := by
  have h1 : 1< (3:ℕ)^k := Nat.one_lt_pow hk.ne' (by decide)
  have h2 : d≤3^k := (Nat.le_of_dvd (by omega : 0<3^k-1) hd).trans (by omega)
  have h3 : d*e<3^k*(6*3^k) := Nat.mul_lt_mul_of_le_of_lt h2
    (show e<6*3^k by omega) (by positivity)
  have h4 : 2*(d*e)*g^2<12*g^2*3^(2*k) := by
    rw [mul_comm 2 k,pow_mul]
    nlinarith only [Nat.mul_lt_mul_of_pos_right h3 (by positivity : 0< g^2)]
  have h5 : 3^(L-2*k)≤12*g^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0< (3:ℕ)^(2*k))
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2*k≤ L)]
    omega
  have h6 : L-2*k<4*g := by
    by_contra! h
    have h7 := Nat.pow_le_pow_left h 2
    have h8 := (rsl_square_power _).trans_le h5
    nlinarith only [h7,h8,Nat.zero_le (g^2)]
  exact ⟨h5,by omega⟩

/-- Apply every cut with its actual support. No assumption on the size of F. -/
def RSLCut (F L g : ℕ) : Prop :=
  (∀ A B e : ℕ, F=A*B → 0< e → B ∣ 3^e-1 →
    let C := Nat.gcd A (RSDRad F L)
    let w := Nat.lcm e (orderOf (3:ZMod C))
    (L≤46656*A ∨ L≤220150628352*w) ∧ w≤ e*C ∧ C ∣ Nat.gcd A g) ∧
  (∀ e : ℕ, 0< e → L≤46656*(F/Nat.gcd F (3^e-1)) ∨
    L≤220150628352*Nat.lcm e (orderOf (3:ZMod (RSDRad F L)))) ∧
  (∀ Z : ℕ, 0< Z → F ∣ g*Z →
    L≤46656*Z ∨ L≤220150628352*orderOf (3:ZMod (Nat.gcd F g))) ∧
  (g=1 → ∀ e : ℕ, 0< e → 220150628352*e< L →
    L≤46656*(F/Nat.gcd F (3^e-1)))

theorem rsl_cut {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    RSLCut (RSFDen (2*(g^2*q)) V) (2*h) g := by
  obtain ⟨hd,ho,he,hx,_⟩ := rsh_candidate hc hL hv
  have hg := (cover_data hc).2.2.2.1
  have hl : 0<2*h := hL ▸ period_pos (cover_data hc)
  have hr : 3^(2*h)=(3^h)^2 := by rw [mul_comm 2 h,pow_mul]
  let F := RSFDen (2*(g^2*q)) V
  let K := (RSFNum (2*(g^2*q)) V)^2
  have hK : K.Coprime F := hd.unit.pow_left 2
  have ht : 512≤2*h → F^2≤2^(2*h/8) →
      ∀ i<2*(2*h/8),2*((K*3^i)%(F^2))≤ F^2 := by
    intro hh hf
    apply rsk_transfer rfl hh hd.pos hf hx
    · rw [hr];exact hd.upper
    rw [hr];exact hd.lower
  refine ⟨fun _ _ _ hab hp hb => rsk_split hd.pos hl ho hK hab hp hb ht hg he,
    fun _ hp => rsk_return hd.pos hl ho hK ht hg he hp,
    fun _ hz hz' => rsk_common hd.pos hl ho hK ht hg he hz hz',?_⟩
  intro h1 e hp hlt
  subst g
  exact rsk_one hd.pos hl ho hK ht he hp hlt

theorem rsl_half {u v q g h d e : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v)) (hd : d ∣ 3^h-1) :
    ∃ M V : ℕ, 3^h=d*M+1 ∧ 0< M ∧ M<4*g ∧
      (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) ∧
      let F := RSFDen (2*(g^2*q)) V
      F ∣ g*(4*M) ∧ (2*h≤186624*M ∨ 2*h≤220150628352*orderOf (3:ZMod (Nat.gcd F g))) ∧
      2*h≤220150628352*g := by
  obtain ⟨hu,_,hvu,hg,_,hU,hpow,_⟩ := cover_data hc
  obtain ⟨_,hd',hle,hup,hq⟩ := pair_bounds (cover_data hc)
  have hd0 : 0< d := by rcases hde with h|h <;> omega
  have he' : e<6*d := by rcases hde with h|h <;> omega
  have hq' : q=d*e := by
    rcases hde with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [hq,h2,show v-u=d by omega]
    rw [hq,h1,show v-u=e by omega,mul_comm]
  have ht : (3^h)^2=2*(g^2*q)+1 := by rw [←pow_mul,mul_comm h,←hL,hpow];ring
  have hs : 0<2*(g^2*q) := by
    have : 0< q := by omega
    positivity
  have hlt : (g*v)^2< (3^h)^2 := by
    rw [mul_pow,hvu,ht]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hU (by positivity : 0< g^2)]
  have hy : g*v≤3^h*(g*u) := by
    have hy' : g*v<3^h := by
      by_contra! hn
      exact (not_le.mpr hlt) (Nat.pow_le_pow_left hn _)
    exact hy'.le.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hg hu))
  obtain ⟨M,hM⟩ := hd
  have hM' : 3^h=d*M+1 := by
    have := Nat.one_le_pow h 3 (by decide)
    omega
  obtain ⟨V,hv,hr⟩ : ∃ V : ℕ, (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) ∧
      ((g*d+g*u=g*v ∧ g*e=g*v+g*u ∧ V+g*v=3^h*(g*u)) ∨
       (g*d=g*v+g*u ∧ g*e+g*u=g*v ∧ V=3^h*(g*u)+g*v)) := by
    rcases hde with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨3^h*(g*u)-g*v,.inr (Nat.sub_add_cancel hy),.inl
        ⟨by rw [←mul_add,h1],by rw [h2,mul_add],Nat.sub_add_cancel hy⟩⟩
    exact ⟨_,.inl rfl,.inr ⟨by rw [h1,mul_add],by rw [←mul_add,h2],rfl⟩⟩
  obtain ⟨h0,h1,h2⟩ := rsl_half_algebra hd0 hg he' hM' ht (by rw [hq'];ring) hs hr
  have hh := (rsl_cut hc hL hv).2.2.1 _ (by positivity) h2
  rw [show 46656*(4*M)=186624*M by ring] at hh
  refine ⟨M,V,hM',h0,h1,hv,h2,hh,?_⟩
  rcases hh with h3|h3
  · omega
  let F := RSFDen (2*(g^2*q)) V
  let B := Nat.gcd F g
  have hb : B ∣ g := Nat.gcd_dvd_right _ _
  have hb0 : 0< B := Nat.pos_of_dvd_of_pos hb hg
  have : NeZero B := ⟨hb0.ne'⟩
  have h4 : orderOf (3:ZMod B)≤ B := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using
      (orderOf_le_card : orderOf (3:ZMod B) ≤ Nat.card (ZMod B))
  exact h3.trans (Nat.mul_le_mul_left _ (h4.trans (Nat.le_of_dvd hg hb)))

theorem rsl_direction {u v q g L d e : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v)) :
    let k := orderOf (3:ZMod d)
    k=L ∨ (2*k=L ∧ L≤220150628352*g) ∨ (3*k≤ L ∧ 3^(L-2*k)≤12*g^2 ∧ L<12*g) := by
  intro k
  obtain ⟨_,_,_,hg,_,_,ht,_⟩ := cover_data hc
  obtain ⟨_,_,_,he,hq⟩ := pair_bounds (cover_data hc)
  have hl := period_pos (cover_data hc)
  have hq' : q=d*e := by
    rcases hde with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [hq,h2,show v-u=d by omega]
    rw [hq,h1,show v-u=e by omega,mul_comm]
  have h6 : e<6*d := by rcases hde with h|h <;> omega
  have hd : d ∣ q := by rw [hq'];exact dvd_mul_right _ _
  have hkL : k ∣ L := (arc_order d L).mpr
    (dvd_trans hd ((arc_order q L).mp (dvd_of_eq hL)))
  have hk : 0< k := Nat.pos_of_dvd_of_pos hkL (by omega)
  have hd' : d ∣ 3^k-1 := (arc_order d k).mp dvd_rfl
  by_cases h1 : k=L
  · exact .inl h1
  right
  by_cases h2 : 2*k=L
  · obtain ⟨_,_,_,_,_,_,_,_,h3⟩ := rsl_half hc (hL.trans h2.symm) hde hd'
    exact .inl ⟨h2,by omega⟩
  have h3 : 3*k≤ L := by
    obtain ⟨j,hj⟩ := hkL
    have h4 : 3≤ j := by
      by_contra! hlt
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> rw [h] at hj <;> omega
    rw [hj,mul_comm]
    exact Nat.mul_le_mul_left _ h4
  rw [hL,hq'] at ht
  exact .inr ⟨h3,rsl_far hk h3 hd' h6 ht hg⟩

theorem rsl_full {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) (hsmall : 220150628352*g< L) :
    orderOf (3:ZMod (v-u))=L ∧ orderOf (3:ZMod (v+u))=L := by
  have hd := (pair_bounds (cover_data hc)).2.1
  have hl := rsl_direction (d:=v-u) (e:=v+u) hc hL (.inl ⟨by omega,rfl⟩)
  have hr := rsl_direction (d:=v+u) (e:=v-u) hc hL (.inr ⟨rfl,by omega⟩)
  dsimp only at hl hr
  constructor
  · rcases hl with h|h|h <;> omega
  rcases hr with h|h|h <;> omega

theorem rsl_at_least_half {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) (hsmall : 12*g≤ L) :
    (orderOf (3:ZMod (v-u))=L ∨ 2*orderOf (3:ZMod (v-u))=L) ∧
    (orderOf (3:ZMod (v+u))=L ∨ 2*orderOf (3:ZMod (v+u))=L) := by
  have hd := (pair_bounds (cover_data hc)).2.1
  have hl := rsl_direction (d:=v-u) (e:=v+u) hc hL (.inl ⟨by omega,rfl⟩)
  have hr := rsl_direction (d:=v+u) (e:=v-u) hc hL (.inr ⟨rfl,by omega⟩)
  dsimp only at hl hr
  constructor
  · rcases hl with h|h|h <;> omega
  rcases hr with h|h|h <;> omega

def RSLSurvives (u v q g : ℕ) : Prop :=
  let L := orderOf (3:ZMod q)
  (∀ h V : ℕ, L=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    RSLCut (RSFDen (2*(g^2*q)) V) L g) ∧
  (220150628352*g< L → orderOf (3:ZMod (v-u))=L ∧ orderOf (3:ZMod (v+u))=L) ∧
  (12*g≤ L → (orderOf (3:ZMod (v-u))=L ∨ 2*orderOf (3:ZMod (v-u))=L) ∧
    (orderOf (3:ZMod (v+u))=L ∨ 2*orderOf (3:ZMod (v+u))=L))

theorem rsl_survival {u v q g : ℕ} (hc : CoverHit u v q g) : RSLSurvives u v q g := by
  refine ⟨?_,rsl_full hc rfl,rsl_at_least_half hc rfl⟩
  intro h V hL hv
  exact hL.symm ▸ rsl_cut hc hL hv

theorem rsl_escape {u v q g L : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=L) (hbad : ¬RSLSurvives u v q g) :
    ∃ i : ℕ, 2≤ i ∧ i+1< L ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2) := by
  have hf : ¬MirrorDigits L ((g*u)^2) := by
    intro hd
    have hc : CoverHit u v q g := by
      refine ⟨hs,?_⟩
      rw [hL]
      exact (mirror_root_digits hs hL.symm).mp hd
    exact hbad (rsl_survival hc)
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^L := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0< L := by
    by_contra! hn
    rw [show L=0 by omega,pow_zero] at hpow
    have hq : 0< q := by omega
    have : 0<2*q*g^2 := by positivity
    omega
  have hx : 2*(g*v)^2+1=2*(g*u)^2+3^L := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hx).1 2) hf

theorem rsl_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g : ℕ, ¬(CoverHit u v q g ∧ RSHSurvives u v q g ∧ RSZSurvives u v q g ∧
      RSLSurvives u v q g) := by
  rw [rsz_reduction]
  constructor
  · exact fun h u v q g hn => h u v q g ⟨hn.1,hn.2.1,hn.2.2.1⟩
  exact fun h u v q g hn => h u v q g ⟨hn.1,hn.2.1,hn.2.2,rsl_survival hn.1⟩

/-- The argument below permits any fixed degree, including the cubic exceptional case. -/
def RSUCost : ℕ → ℕ → ℕ
  | 0, B => 2*B
  | d+1, B => 4*B^2*RSUCost d (4*B^2)

theorem rsu_cost (d B : ℕ) (hB : 0< B) : 2*B≤ RSUCost d B := by
  induction d generalizing B with
  | zero => simp [RSUCost]
  | succ d ih =>
    rw [RSUCost]
    have h := ih (4*B^2) (by positivity)
    have h1 : 2*B≤4*B^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem rsu_pair {n B J : ℕ} (hB : 0< B) (hJ : J=4*B^2) (hn : 8*B*J≤ n)
    (Z : ℕ → ℂ) (hz : ∀ j, ‖Z j‖=1) (hb : (n:ℝ)≤ B*‖∑ i : Fin n,Z i.val‖) :
    ∃ a b : ℕ, a< J ∧ b< a ∧
      (n:ℝ)≤ J*‖∑ i : Fin n, Z (i.val+a)*conj (Z (i.val+b))‖ := by
  let S := ∑ i : Fin n,Z i.val
  let U := fun a => ∑ i : Fin n,Z (i.val+a)
  have h1 : ‖(J:ℂ)*S-∑ a ∈ range J,U a‖≤ (J:ℝ)*(2*J:ℝ) := by
    have he : (J:ℂ)*S=∑ _a ∈ range J,S := by rw [sum_const,card_range,nsmul_eq_mul]
    rw [he,←sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _a ∈ range J,(2*J:ℝ) := by
        apply sum_le_sum
        intro a ha
        apply le_trans (rse_window Z hz a n)
        have := (mem_range.mp ha).le
        gcongr
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have h2 : (J:ℝ)*‖S‖≤ J*(2*J:ℝ)+‖∑ a ∈ range J,U a‖ := by
    have hu := norm_add_le ((J:ℂ)*S-∑ a ∈ range J,U a) (∑ a ∈ range J,U a)
    rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hu
    linarith only [hu,h1]
  let W := fun i : Fin n => fun a : ℕ => Z (i.val+a)
  have h3 : 3*(J:ℝ)*Fintype.card (Fin n)≤4*B*‖∑ a ∈ range J, ∑ i,W i a‖ := by
    rw [Fintype.card_fin]
    change 3*(J:ℝ)*n≤4*B*‖∑ a ∈ range J,U a‖
    change (n:ℝ)≤ B*‖S‖ at hb
    have h4 : (8:ℝ)*B*J≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) J),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) B),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) J)]
  obtain ⟨a,b,ha,hb',hne,hh⟩ := rse_large_pair hB hJ
    (by rw [Fintype.card_fin];exact lt_of_lt_of_le (by rw [hJ];positivity) hn) W (fun _ _ => hz _) h3
  rw [Fintype.card_fin] at hh
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨b,a,hb',h,?_⟩
    have he : (∑ i,W i b*conj (W i a))=conj (∑ i,W i a*conj (W i b)) := by
      simp only [map_sum,map_mul,starRingEnd_self_apply,mul_comm]
    change (n:ℝ)≤ J*‖∑ i,W i b*conj (W i a)‖
    rw [he,RCLike.norm_conj];exact hh
  exact ⟨a,b,ha,h,hh⟩

theorem rsu_geometric {B n : ℕ} (Z : ℕ → ℂ) (hz : ∀ j, ‖Z j‖=1) (u : ℂ)
    (hs : ∀ j, Z (j+1)=Z j*u) (hb : (n:ℝ)≤ B*‖∑ i : Fin n,Z i.val‖) :
    (n:ℝ)*‖u-1‖≤2*B := by
  have h := rse_window Z hz 1 n
  simp_rw [hs,←sum_mul] at h
  let S := ∑ i : Fin n,Z i.val
  change ‖S-S*u‖≤2*((1:ℕ):ℝ) at h
  rw [norm_sub_rev,←mul_sub_one,norm_mul,Nat.cast_one,mul_one] at h
  change (n:ℝ)≤ B*‖S‖ at hb
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) B),mul_le_mul_of_nonneg_right hb (norm_nonneg (u-1))]

theorem rsu_linear {R : Type} [CommRing R] (C z : R) (hz : C*z^2=0) (m : ℕ) :
    C*(1+z)^m=C+(m:R)*(C*z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,←mul_assoc,ih,Nat.cast_succ]
    linear_combination (norm := ring) (m:R)*hz

theorem rsu_delta {R : Type} [CommRing R] (C z : R) {d a b : ℕ}
    (hz : C*z^(d+2)=0) (h : b≤ a) :
    let D := C*((1+z)^a-(1+z)^b)
    D*z^d=(↑(a-b:ℕ):R)*(C*z^(d+1)) ∧ D*z^(d+1)=0 := by
  intro D
  have hd : (C*z^d)*z^2=0 := by rw [mul_assoc,←pow_add];exact hz
  have h1 : D*z^d=(↑(a-b:ℕ):R)*(C*z^(d+1)) := by
    rw [show D*z^d=(C*z^d)*((1+z)^a-(1+z)^b) by unfold D;ring,
      mul_sub,rsu_linear _ _ hd a,rsu_linear _ _ hd b,Nat.cast_sub h,pow_succ]
    ring
  refine ⟨h1,?_⟩
  rw [pow_succ,←mul_assoc,h1,mul_assoc,mul_assoc,←pow_succ,hz,mul_zero]

theorem rsu_induction {M n d B : ℕ} [NeZero M] (C z : ZMod M)
    (hz : C*z^(d+2)=0) (hB : 0< B) (hn : 12*(RSUCost d B)^2≤ n)
    (hw : (n:ℝ)≤ B*‖∑ j : Fin n,ZMod.stdAddChar (C*(1+z)^j.val)‖) :
    ∃ a : ℕ, 0< a ∧ a≤ RSUCost d B ∧
      (n:ℝ)*‖ZMod.stdAddChar (C*z^(d+1))^a-1‖≤ RSUCost d B := by
  induction d generalizing C B with
  | zero =>
    refine ⟨1,by decide,by rw [RSUCost];omega,?_⟩
    rw [RSUCost,pow_one,pow_one,Nat.cast_mul,Nat.cast_ofNat]
    apply rsu_geometric (fun i => ZMod.stdAddChar (C*(1+z)^i)) (fun _ => cb_norm _) _ _ hw
    intro j
    rw [←AddChar.map_add_eq_mul,rsu_linear _ _ hz,rsu_linear _ _ hz,Nat.cast_succ]
    congr 1
    ring
  | succ d ih =>
    let J := 4*B^2
    have hJ : 0< J := by unfold J;positivity
    have hj : B≤ J := by unfold J;nlinarith
    have hh := rsu_cost d J hJ
    have he : RSUCost (d+1) B=J*RSUCost d J := rfl
    have hle : J≤ RSUCost (d+1) B := by rw [he];exact Nat.le_mul_of_pos_right _ (by omega)
    have hlo : RSUCost d J≤ RSUCost (d+1) B := by rw [he];exact Nat.le_mul_of_pos_left _ hJ
    have h0 : 8*B*J≤ n := by
      apply le_trans _ hn
      rw [sq (RSUCost (d+1) B),←mul_assoc 12]
      exact Nat.mul_le_mul (by omega) hle
    let Z := fun i => ZMod.stdAddChar (C*(1+z)^i)
    obtain ⟨a,b,ha,hb,hc⟩ := rsu_pair hB rfl h0 Z (fun _ => cb_norm _) hw
    let D := C*((1+z)^a-(1+z)^b)
    have hD (i : ℕ) : Z (i+a)*conj (Z (i+b))=ZMod.stdAddChar (D*(1+z)^i) := by
      unfold Z D
      rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,pow_add,pow_add]
      congr 1
      ring
    simp_rw [hD] at hc
    obtain ⟨h1,h2⟩ := rsu_delta C z (d:=d+1) hz hb.le
    obtain ⟨m,hm,hl,hs⟩ := ih D h2 hJ
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)).trans hn) hc
    refine ⟨(a-b)*m,Nat.mul_pos (Nat.sub_pos_of_lt hb) hm,?_,?_⟩
    · rw [he]
      exact Nat.mul_le_mul (by omega) hl
    apply le_trans _ (show (RSUCost d J:ℝ)≤ RSUCost (d+1) B by exact_mod_cast hlo)
    rw [pow_mul,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,←h1]
    exact hs

theorem rsu_row {M n d : ℕ} [NeZero M] (C z : ZMod M)
    (hz : z^(d+2)=0) (hn : 12*(RSUCost d 3)^2≤ n)
    (hw : ∀ i< n,2*(C*(1+z)^i).val≤ M) :
    ∃ a : ℕ, 0< a ∧ a≤2*RSUCost d 3 ∧
      (n:ℝ)*‖ZMod.stdAddChar (C*z^(d+1))^a-1‖≤ (2*RSUCost d 3:ℕ) := by
  obtain ⟨f,hf,hf',h⟩ := rsp_select (fun i => C*(1+z)^i) hw
  simp only [←mul_assoc] at h
  obtain ⟨b,hb,hb',h1⟩ := rsu_induction ((f:ZMod M)*C) z
    (by rw [hz,mul_zero]) (by decide) hn h
  refine ⟨f*b,Nat.mul_pos hf hb,Nat.mul_le_mul hf' hb',?_⟩
  rw [pow_mul,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,←mul_assoc]
  exact h1.trans (by exact_mod_cast (show RSUCost d 3≤2*RSUCost d 3 by omega))

theorem rsu_compare {A N : ℕ} (hn : 0< N) (hh : 12*A^2≤ N) {z : ℂ} (hz : ‖z‖=1) {a b : ℕ} (hb : b≤ A)
    (ha : (N:ℝ)*‖z^a-1‖≤ (A:ℝ)) :
    2*(b:ℝ)*‖z^a-1‖≤ (a:ℝ)*‖(z^3)^b-1‖ := by
  have hu : (↑(3*b:ℕ):ℝ)*‖z^a-1‖≤1/4 := by
    have h1 : (↑(3*b:ℕ):ℝ)≤3*(A:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 3 hb
    have h2 : 12*(A:ℝ)^2≤ N := by exact_mod_cast hh
    apply le_of_mul_le_mul_left _ (show 0< (N:ℝ) by positivity)
    calc
      _ = (↑(3*b:ℕ):ℝ)*(N*‖z^a-1‖) := by ring
      _ ≤ (3*(A:ℝ))*A := mul_le_mul h1 ha (by positivity) (by positivity)
      _ ≤ _ := by linarith only [h2]
  have h1 := rsp_lower (z:=z^a) (by rw [norm_pow,hz,one_pow]) hu
  have h2 := rsp_upper (z:=(z^3)^b) (by simp only [norm_pow,hz,one_pow]) a
  rw [show ((z^3)^b)^a=(z^a)^(3*b) by simp only [←pow_mul];congr 1;ring] at h2
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (norm_nonneg (z^a-1))]

theorem rsu_expand {A N : ℕ} (hn : 0< N) (hh : 12*A^2≤ N) {U : ℕ → ℂ} (hu : ∀ i, ‖U i‖=1) (hs : ∀ i, U (i+1)=(U i)^3)
    (t : ℕ) (hw : ∀ i≤ t, ∃ b : ℕ,0< b ∧ b≤ A ∧ (N:ℝ)*‖U i^b-1‖≤ (A:ℝ))
    {a : ℕ} (ha : (N:ℝ)*‖U 0^a-1‖≤ (A:ℝ)) (ha0 : a≠0) :
    (N:ℝ)*2^t*‖U 0^a-1‖≤ (A:ℝ)*(a:ℝ) := by
  induction t generalizing U a with
  | zero =>
    have h : (1:ℝ)≤ a := by exact_mod_cast (by omega : 1≤ a)
    rw [pow_zero,mul_one]
    exact ha.trans (le_mul_of_one_le_right (by positivity) h)
  | succ t ih =>
    obtain ⟨b,hb,hb',hv⟩ := hw 1 (by omega)
    have h1 := ih (U:=fun i => U (i+1)) (fun i => hu _) (fun i => hs _) (fun i hi =>
      hw (i+1) (by omega)) hv hb.ne'
    have h2 := rsu_compare hn hh (hu 0) hb' ha
    rw [←hs] at h2
    apply le_of_mul_le_mul_left _ (show 0< (b:ℝ) by positivity)
    rw [pow_succ]
    change (N:ℝ)*2^t*‖U 1^b-1‖≤ (A:ℝ)*(b:ℝ) at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤ (N:ℝ)*2^t)]

theorem rsu_force {M t A N : ℕ} (hn : 0< N) (hh : 12*A^2≤ N) [NeZero M] (hM : M≤2^t) (x : ZMod M)
    (hw : ∀ i≤ t,∃ b : ℕ,0< b ∧ b≤ A ∧
      (N:ℝ)*‖ZMod.stdAddChar (x*3^i)^b-1‖≤ (A:ℝ)) :
    ∃ a : ℕ, 0< a ∧ a≤ A ∧ (a:ZMod M)*x=0 := by
  let U := fun i : ℕ => ZMod.stdAddChar (x*3^i)
  have hu (i : ℕ) : ‖U i‖=1 := cb_norm _
  have hs (i : ℕ) : U (i+1)=(U i)^3 := by
    unfold U
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_ofNat,pow_succ]
    congr 1
    ring
  obtain ⟨a,ha,ha',h⟩ := hw 0 (by omega)
  refine ⟨a,ha,ha',?_⟩
  have h1 := rsu_expand hn hh hu hs t hw h ha.ne'
  have h2 : (M:ℝ)*‖U 0^a-1‖≤1/4 := by
    have hx : (M:ℝ)≤2^t := by exact_mod_cast hM
    have hy : (a:ℝ)≤ A := by exact_mod_cast ha'
    have h0 : 12*(A:ℝ)^2≤ N := by exact_mod_cast hh
    apply le_of_mul_le_mul_left _ (show 0< (N:ℝ) by positivity)
    rw [←mul_assoc]
    apply le_trans (b:=((N:ℝ)*2^t)*‖U 0^a-1‖)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (norm_nonneg _)
    apply le_trans h1
    nlinarith only [h0,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) A),sq_nonneg (A:ℝ)]
  have h3 : (U 0^a)^M=1 := by
    unfold U
    rw [←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
  have h4 := rsp_lower (z:=U 0^a) (by rw [norm_pow,hu,one_pow]) h2
  rw [h3,sub_self,norm_zero,mul_zero] at h4
  have hz : U 0^a=1 := by
    by_contra hh
    have h0 := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
    have hm := NeZero.pos M
    exact (not_lt_of_ge h4) (by positivity)
  unfold U at hz
  rw [pow_zero,mul_one,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
    ←(ZMod.stdAddChar (N:=M)).map_zero_eq_one] at hz
  exact ZMod.injective_stdAddChar hz

def RSUMax (d : ℕ) := 2*RSUCost d 3

def RSUWidth (d : ℕ) := 12*(RSUMax d)^2

theorem rsu_positive (d : ℕ) :
    0< RSUMax d ∧ 0< RSUWidth d ∧ 12*(RSUCost d 3)^2≤ RSUWidth d := by
  have h := rsu_cost d 3 (by decide)
  have h0 : 0< RSUMax d := by unfold RSUMax;omega
  exact ⟨h0,by unfold RSUWidth;positivity,
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold RSUMax;omega) _)⟩

theorem rsu_band {M n k c i d : ℕ} [NeZero M] (hn : 12*(RSUCost d 3)^2≤ n)
    (hm : M ∣ (3^k-1)^(d+2))
    (h : ∀ j< n,2*((c*3^(i+k*j))%M)≤ M) :
    ∃ a : ℕ, 0< a ∧ a≤ RSUMax d ∧
      (n:ℝ)*‖RSEWave M (c*(3^k-1)^(d+1)) i ^ a-1‖≤ RSUMax d := by
  let z : ZMod M := ↑((3:ℕ)^k-1)
  let C : ZMod M := c*3^i
  have hz : z^(d+2)=0 := by
    unfold z
    rw [←Nat.cast_pow];exact (ZMod.natCast_eq_zero_iff _ _).mpr hm
  have hk : (3:ZMod M)^k=1+z := by
    unfold z
    rw [Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    ring
  have hw (j : ℕ) (hj : j< n) : 2*(C*(1+z)^j).val≤ M := by
    have he : C*(1+z)^j=↑(c*3^(i+k*j):ℕ) := by
      unfold C
      rw [←hk,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul,Nat.cast_ofNat]
      ring
    rw [he,ZMod.val_natCast];exact h j hj
  have he : RSEWave M (c*(3^k-1)^(d+1)) i=ZMod.stdAddChar (C*z^(d+1)) := by
    unfold RSEWave C z
    rw [Nat.cast_mul,Nat.cast_pow]
    congr 1
    ring
  rw [he]
  exact rsu_row C z hz hn hw

/-- A row may choose its own small frequency. Adjacent rows force exact agreement. -/
theorem rsu_grid {M k c t d : ℕ} [NeZero M] (hM : M≤2^t) (hm : M ∣ (3^k-1)^(d+2))
    (hc : c.Coprime M)
    (h : ∀ i≤ t,∀ j< RSUWidth d,2*((c*3^(i+k*j))%M)≤ M) :
    ∃ a : ℕ,0< a ∧ a≤ RSUMax d ∧ M ∣ a*(3^k-1)^(d+1) := by
  have hw (i : ℕ) (hi : i≤ t) := rsu_band (rsu_positive d).2.2 hm (h i hi)
  simp only [RSEWave] at hw
  obtain ⟨a,ha,ha',hx⟩ := rsu_force (rsu_positive d).2.1 (le_refl (RSUWidth d) : 12*(RSUMax d)^2≤ RSUWidth d) hM (↑(c*(3^k-1)^(d+1):ℕ)) hw
  refine ⟨a,ha,ha',hc.symm.dvd_of_dvd_mul_left ?_⟩
  rw [mul_left_comm]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_mul];exact hx

theorem rsu_drop {M k d a : ℕ} (hm : M ∣ (3^k-1)^(d+2))
    (ha : M ∣ a*(3^k-1)^(d+1)) :
    M ∣ (3^(k*a)-1)^(d+1) := by
  obtain ⟨S,z,_,hS,hz,_⟩ := geom_expansion (3^k-1) a
  rw [Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide)),←pow_mul] at hS
  rw [hS,Nat.add_sub_cancel,mul_pow,mul_comm]
  apply dvd_trans (b:=S*(3^k-1)^(d+1)) _ (mul_dvd_mul_right (dvd_pow_self S (by omega)) _)
  rw [hz,add_mul]
  refine dvd_add ha ?_
  rw [mul_comm (3^k-1) z,mul_assoc,←pow_succ']
  exact dvd_mul_of_dvd_right hm _

def RSUGap : ℕ → ℕ
  | 0 => 1
  | d+1 => max (RSUWidth d) (RSUGap d*RSUMax d)

/-- For a fixed exponent this gives a length-independent multiple of the step.
    The row hypotheses concern the original numerator at every descent. -/
theorem rsu_descend {M k c n d : ℕ} [NeZero M] (hk : 0< k)
    (hm : M ∣ (3^k-1)^(d+1)) (hc : c.Coprime M) (hM : M≤2^n)
    (hv : ∀ i<2*n,2*((c*3^i)%M)≤ M) (hn : RSUGap d*k≤ n) :
    ∃ s : ℕ, 0< s ∧ s≤ RSUGap d*k ∧ M ∣ 3^s-1 := by
  induction d generalizing k with
  | zero => exact ⟨k,hk,by simp [RSUGap],by simpa using hm⟩
  | succ d ih =>
    have h1 := Nat.mul_le_mul_right k (show RSUWidth d≤ RSUGap (d+1) from le_max_left _ _)
    obtain ⟨a,ha,ha',hd⟩ := rsu_grid hM hm hc (by
      intro i hi j hj
      apply hv
      have hh := Nat.mul_lt_mul_of_pos_right hj hk
      rw [mul_comm k j]
      omega)
    have h2 : RSUGap d*(k*a)≤ RSUGap (d+1)*k := by
      rw [mul_comm k a,←mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ha').trans (le_max_right _ _))
    obtain ⟨s,hs,hs',hm'⟩ := ih (Nat.mul_pos hk ha) (rsu_drop hm hd) (h2.trans hn)
    exact ⟨s,hs,hs'.trans h2,hm'⟩

theorem rsu_size {M k n d : ℕ} (hk : 0< k) (hm : M ∣ (3^k-1)^d)
    (hn : 2*d*k≤ n) : M≤2^n := by
  have h0 : 0<3^k-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by decide))
  calc
    _ ≤ (3^k-1)^d := Nat.le_of_dvd (by positivity) hm
    _ ≤ ((2^2)^k)^d := Nat.pow_le_pow_left
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide : 3≤ (2:ℕ)^2) _)) _
    _ = (2:ℕ)^(2*d*k) := by rw [←pow_mul,←pow_mul];ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hn

def RSUWindow (d : ℕ) := max 512 (max (16*(d+1)) (8*RSUGap d))

theorem rsu_period {M F L k c d : ℕ} (_hf : 0< F) (hk : 0< k)
    (ho : L≤ orderOf (3:ZMod F)) (hd : F ∣ M) (hm : M ∣ (3^k-1)^(d+1))
    (hc : c.Coprime M)
    (hv : 512≤ L → M≤2^(L/8) → ∀ i<2*(L/8),2*((c*3^i)%M)≤ M) :
    L≤ RSUWindow d*k := by
  by_contra! h
  have h1 := Nat.mul_le_mul_right k (show 512≤ RSUWindow d from le_max_left _ _)
  have h2 := Nat.mul_le_mul_right k (show 16*(d+1)≤ RSUWindow d from
    le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 := Nat.mul_le_mul_right k (show 8*RSUGap d≤ RSUWindow d from
    le_trans (le_max_right _ _) (le_max_right _ _))
  rw [mul_assoc] at h2 h3
  have h4 := rsu_size hk hm (n:=L/8) (by rw [mul_assoc];omega)
  have h5 : 0<3^k-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by decide))
  have h0 := Nat.pos_of_dvd_of_pos hm (Nat.pow_pos h5)
  have : NeZero M := ⟨h0.ne'⟩
  obtain ⟨s,hs,hs',hms⟩ := rsu_descend hk hm hc h4 (hv (by omega) h4) (by omega)
  have h5 := Nat.le_of_dvd hs ((arc_order F s).mpr (dvd_trans hd hms))
  omega

theorem rsu_fourth {F L k c : ℕ} (hf : 0< F) (hk : 0< k)
    (ho : L≤ orderOf (3:ZMod F)) (hm : F^2 ∣ (3^k-1)^4)
    (hc : c.Coprime (F^2))
    (hv : 512≤ L → F^2≤2^(L/8) → ∀ i<2*(L/8),2*((c*3^i)%(F^2))≤ F^2) :
    L≤2^71*k := by
  have h := rsu_period (d:=3) hf hk ho (dvd_pow_self F (by decide)) hm hc hv
  exact le_trans h (Nat.mul_le_mul_right _ (by decide : RSUWindow 3≤2^71))

theorem rsy_val {p b K : ℕ} (hp : p.Prime) (hb : 0< b) (hk : 0< K)
    (hd : p ∣ 3^b-1) :
    (3^(2*b*K)-1).factorization p=(3^(2*b)-1).factorization p+K.factorization p := by
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  by_cases h2 : p=2
  · subst p
    have h1 := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide)
      (by positivity : 2*b*K≠0) (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    have h2 := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide)
      (by positivity : 2*b≠0) (even_iff_two_dvd.mpr (dvd_mul_right _ _))
    rw [padicValNat.mul (by positivity : 2*b≠0) hk.ne'] at h1
    omega
  have h : Fact p.Prime := ⟨hp⟩
  have hh : 1< (3:ℕ)^(2*b) := Nat.one_lt_pow (by positivity) (by decide)
  have ht := dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left b 2))
  have h3 : ¬p ∣ 3^(2*b) := by
    intro hx
    have h4 : p ∣ 1 := by
      apply (Nat.dvd_add_iff_right ht).mpr
      rw [Nat.sub_add_cancel hh.le]
      exact hx
    exact hp.not_dvd_one h4
  have hw := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) hh ht h3 hk.ne'
  rw [one_pow,←pow_mul] at hw
  exact hw

theorem rsy_halve {F b K Z : ℕ} (hf : 0< F) (hb : 0< b) (hk : 0< K)
    (hz : Squarefree Z) (hs : F ∣ 3^(b*(K^2*Z))-1)
    (hr : ∀ p : ℕ, p.Prime → p ∣ F → p ∣ 3^b-1) :
    F ∣ (3^(2*b*K)-1)^2 := by
  have hz0 := Nat.pos_of_ne_zero hz.ne_zero
  have h0 (n : ℕ) (hn : 0< n) : 0<3^n-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by decide))
  have h1 := h0 (2*b*K) (by positivity)
  have h2 := h0 (2*b*(K^2*Z)) (by positivity)
  have hh := dvd_trans hs (Nat.pow_sub_one_dvd_pow_sub_one 3
    (show b*(K^2*Z) ∣ 2*b*(K^2*Z) by rw [mul_assoc 2];exact dvd_mul_left _ _))
  have hu := (Nat.factorization_le_iff_dvd hf.ne' h2.ne').mpr hh
  apply (Nat.factorization_le_iff_dvd hf.ne' (by positivity)).mp
  intro p
  by_cases hj : 0< F.factorization p
  · have hp : p.Prime := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_prime F hn] at hj
      omega
    have hd := hr p hp ((hp.dvd_iff_one_le_factorization hf.ne').mpr hj)
    have hv := rsy_val hp hb hk hd
    have hw := rsy_val hp hb (by positivity : 0< K^2*Z) hd
    have ht := (hp.dvd_iff_one_le_factorization (h0 _ (by positivity : 0<2*b)).ne').mp
      (dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left b 2)))
    have hl := hz.natFactorization_le_one p
    rw [Nat.factorization_mul (by positivity) hz.ne_zero,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hw
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have hg := hu p
    omega
  omega

/-- K^2 * Z is the quotient L/b with Z squarefree. Only the square root K
    is used to lengthen b. This simultaneously covers all missing prime powers. -/
theorem rsy_quotient {F b L : ℕ} (hf : 0< F) (hb : 0< b) (hl : 0< L)
    (hs : F ∣ 3^L-1) (hbl : b ∣ L)
    (hr : ∀ p : ℕ, p.Prime → p ∣ F → p ∣ 3^b-1)
    (hw : ∀ k : ℕ, 0< k → F^2 ∣ (3^k-1)^4 → L≤2^71*k) :
    (∃ K Z : ℕ, 0< K ∧ Squarefree Z ∧ L=b*(K^2*Z) ∧ K*Z≤2^72) ∧ L≤2^144*b := by
  obtain ⟨j,hj⟩ := hbl
  obtain ⟨Z,K,hkz,hz⟩ := Nat.sq_mul_squarefree j
  have he : L=b*(K^2*Z) := by rw [hkz,hj]
  have hk : 0< K := by
    by_contra! h0
    rw [show K=0 by omega] at he
    simp only [Nat.zero_pow (by decide : 0<(2:ℕ)),zero_mul,mul_zero] at he
    omega
  have ht := rsy_halve hf hb hk hz (by rwa [←he]) hr
  have h1 := pow_dvd_pow_of_dvd ht 2
  rw [←pow_mul,show (2:ℕ)*2=4 by decide] at h1
  have h2 := hw _ (by positivity) h1
  have h3 : K*Z≤2^72 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0< b*K)
    rw [show b*K*(K*Z)=L by rw [he];ring,show b*K*2^72=2^71*(2*b*K) by ring]
    exact h2
  refine ⟨⟨K,Z,hk,hz,he,h3⟩,?_⟩
  have h4 : K≤2^72 := (Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero hz.ne_zero)).trans h3
  rw [he,mul_comm (2^144),show K^2*Z=K*(K*Z) by ring]
  exact Nat.mul_le_mul_left b ((Nat.mul_le_mul h4 h3).trans (by decide))

theorem rsy_any {F b L : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hr : ∀ p : ℕ, p.Prime → p ∣ F → p ∣ 3^b-1)
    (hw : ∀ k : ℕ, 0< k → F^2 ∣ (3^k-1)^4 → L≤2^71*k) :
    L≤2^144*Nat.gcd b L := by
  have hret (p : ℕ) (hp : p.Prime) (hd : p ∣ F) : p ∣ 3^(Nat.gcd b L)-1 := by
    apply (arc_order p _).mp
    exact Nat.dvd_gcd ((arc_order p b).mpr (hr p hp hd))
      ((arc_order p L).mpr (dvd_trans hd hs))
  exact (rsy_quotient hf (Nat.gcd_pos_of_pos_right b hl) hl hs (Nat.gcd_dvd_right _ _) hret hw).2

open Finset

def RSYOutside (F b : ℕ) : ℕ := ∏ p ∈ F.primeFactors.filter (fun p => ¬p ∣ 3^b-1), p

theorem rsy_outside {F L : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hw : ∀ k : ℕ, 0< k → F^2 ∣ (3^k-1)^4 → L≤2^71*k) (b : ℕ) :
    let R := RSYOutside F b
    let r := orderOf (3:ZMod R)
    let w := Nat.lcm (Nat.gcd b L) r
    R ∣ F ∧ 0< r ∧ r≤ R ∧ w ∣ L ∧
    (∃ K Z : ℕ, 0< K ∧ Squarefree Z ∧ L=w*(K^2*Z) ∧ K*Z≤2^72) ∧
    L≤2^144*w ∧ w≤ Nat.gcd b L*R := by
  intro R r w
  have hR : R ∣ F := dvd_trans
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd F)
  have hr : r ∣ L := (arc_order _ _).mpr (dvd_trans hR hs)
  have hr0 := Nat.pos_of_dvd_of_pos hr hl
  have : NeZero R := ⟨(Nat.pos_of_dvd_of_pos hR hf).ne'⟩
  have hR1 : r≤ R := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card,r] using
      (orderOf_le_card : orderOf (3:ZMod R) ≤ Nat.card (ZMod R))
  have hb := Nat.gcd_pos_of_pos_right b hl
  have hw0 : 0< w := Nat.lcm_pos hb hr0
  have hwl : w ∣ L := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) hr
  have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ F) : p ∣ 3^w-1 := by
    by_cases h : p ∣ 3^b-1
    · apply (arc_order p _).mp
      exact dvd_trans (Nat.dvd_gcd ((arc_order p b).mpr h)
        ((arc_order p L).mpr (dvd_trans hd hs))) (Nat.dvd_lcm_left _ _)
    have hm : p ∣ R := dvd_prod_of_mem (fun z : ℕ => z)
      (mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hf.ne').mpr ⟨hp,hd⟩,h⟩)
    exact dvd_trans hm ((arc_order R w).mp (Nat.dvd_lcm_right _ _))
  obtain ⟨h1,h2⟩ := rsy_quotient hf hw0 hl hs hwl hall hw
  refine ⟨hR,hr0,hR1,hwl,h1,h2,?_⟩
  exact le_trans (Nat.le_of_dvd (Nat.mul_pos hb hr0) (Nat.lcm_dvd (dvd_mul_right _ _)
    (dvd_mul_left _ _))) (Nat.mul_le_mul_left _ hR1)

theorem rsy_witness {F b L : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hw : ∀ k : ℕ, 0< k → F^2 ∣ (3^k-1)^4 → L≤2^71*k)
    (hcut : 2^144*Nat.gcd b L< L) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ F ∧ ¬p ∣ 3^b-1 := by
  by_contra! hn
  refine (not_le.mpr hcut) (rsy_any hf hl hs ?_ hw)
  intro p hp hd
  by_cases he : p=2
  · subst p
    have h3 : 3^b%2=1 := by rw [Nat.pow_mod];simp
    omega
  exact hn p hp he hd

/-- One and the same odd prime survives all the factors, even after squaring
    the denominator. The chosen frequency may be either 1 or 2. -/
theorem rsy_product {F L b f c t : ℕ} {I : Type} (s : Finset I) (a : I → ℕ)
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hc : c.Coprime F)
    (hw : ∀ k : ℕ, 0< k → F^2 ∣ (3^k-1)^4 → L≤2^71*k)
    (hcut : 2^144*Nat.gcd b L< L) (ha : ∀ i ∈ s,a i ∣ b) (hfreq : f=1 ∨ f=2) :
    let V := f*c*3^t*∏ i ∈ s,(3^(a i)-1)
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ F ∧ ¬p ∣ V ∧
      p^(2*F.factorization p) ∣ F^2/Nat.gcd (F^2) V := by
  intro V
  obtain ⟨p,hp,hp2,hpf,hp1⟩ := rsy_witness hf hl hs hw hcut
  have hn : ¬p ∣ f := by
    rcases hfreq with rfl|rfl
    · exact hp.not_dvd_one
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnc : ¬p ∣ c := fun hd => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hpf)
  have h3 : ¬p ∣ 3 := by
    intro h
    have h1 := dvd_trans hpf hs
    have h2 := dvd_pow h hl.ne'
    have ht : p ∣ 1 := by
      apply (Nat.dvd_add_iff_right h1).mpr
      rw [Nat.sub_add_cancel (Nat.one_le_pow L 3 (by decide))]
      exact h2
    exact hp.not_dvd_one ht
  have hV : ¬p ∣ V := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact (hp.dvd_mul.mp h).elim hn hnc
      exact h3 (hp.dvd_of_dvd_pow h)
    obtain ⟨i,hi,hpi⟩ := hp.prime.exists_mem_finset_dvd h
    exact hp1 (dvd_trans hpi (Nat.pow_sub_one_dvd_pow_sub_one 3 (ha i hi)))
  refine ⟨p,hp,hp2,hpf,hV,?_⟩
  have hco := (hp.coprime_iff_not_dvd.mpr hV).of_dvd_right (Nat.gcd_dvd_right (F^2) V)
  apply (hco.pow_left _).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm 2, pow_mul]
  exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) 2

def RSYKeep (F L : ℕ) : Prop :=
  (∀ k d : ℕ, 0< k → F^2 ∣ (3^k-1)^(d+1) → L≤ RSUWindow d*k) ∧
  (∀ b : ℕ, (∀ p : ℕ, p.Prime → p ∣ F → p ∣ 3^b-1) → L≤2^144*Nat.gcd b L) ∧
  (∀ b : ℕ, let R := RSYOutside F b
    let r := orderOf (3:ZMod R)
    let w := Nat.lcm (Nat.gcd b L) r
    R ∣ F ∧ 0< r ∧ r≤ R ∧ w ∣ L ∧
    (∃ K Z : ℕ, 0< K ∧ Squarefree Z ∧ L=w*(K^2*Z) ∧ K*Z≤2^72) ∧
    L≤2^144*w ∧ w≤ Nat.gcd b L*R)

theorem rsy_candidate {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    RSYKeep (RSFDen (2*(g^2*q)) V) (2*h) := by
  obtain ⟨hd,ho,_,hx,_⟩ := rsh_candidate hc hL hv
  have hl : 0<2*h := hL ▸ period_pos (cover_data hc)
  have hr : 3^(2*h)=(3^h)^2 := by rw [mul_comm 2 h,pow_mul]
  let F := RSFDen (2*(g^2*q)) V
  let K := (RSFNum (2*(g^2*q)) V)^2
  have hK : K.Coprime (F^2) := (hd.unit.pow_left 2).pow_right 2
  have ht : 512≤2*h → F^2≤2^(2*h/8) →
      ∀ i<2*(2*h/8),2*((K*3^i)%(F^2))≤ F^2 := by
    intro hh hf
    apply rsk_transfer rfl hh hd.pos hf hx
    · rw [hr];exact hd.upper
    rw [hr];exact hd.lower
  have hs : F ∣ 3^(2*h)-1 := (arc_order _ _).mp (dvd_of_eq ho)
  have hw (k : ℕ) (hk : 0< k) (hm : F^2 ∣ (3^k-1)^4) : 2*h≤2^71*k :=
    rsu_fourth hd.pos hk ho.ge hm hK ht
  exact ⟨fun k d hk hm => rsu_period hd.pos hk ho.ge (dvd_pow_self F (by decide : (2:ℕ)≠0))
    hm hK ht,fun _ hb => rsy_any hd.pos hl hs hb hw,rsy_outside hd.pos hl hs hw⟩

theorem rsy_escape {u v q g h V : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u))
    (hbad : ¬RSYKeep (RSFDen (2*(g^2*q)) V) (2*h)) :
    ∃ i : ℕ, 2≤ i ∧ i+1<2*h ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2) := by
  have hf : ¬MirrorDigits (2*h) ((g*u)^2) := by
    intro hd
    have hc : CoverHit u v q g := by
      refine ⟨hs,?_⟩
      rw [hL]
      exact (mirror_root_digits hs hL.symm).mp hd
    exact hbad (rsy_candidate hc hL hv)
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^(2*h) := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0<2*h := by
    by_contra! hn
    rw [show 2*h=0 by omega,pow_zero] at hpow
    have hq : 0< q := by omega
    have : 0<2*q*g^2 := by positivity
    omega
  have hx : 2*(g*v)^2+1=2*(g*u)^2+3^(2*h) := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hx).1 2) hf

def RSYSurvives (u v q g : ℕ) : Prop :=
  ∀ h V : ℕ, orderOf (3:ZMod q)=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    RSYKeep (RSFDen (2*(g^2*q)) V) (2*h)

theorem rsy_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g : ℕ, ¬(CoverHit u v q g ∧ RSHSurvives u v q g ∧ RSZSurvives u v q g ∧
      RSLSurvives u v q g ∧ RSYSurvives u v q g) := by
  rw [rsl_reduction]
  constructor
  · exact fun h u v q g hn => h u v q g ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩
  exact fun h u v q g hn => h u v q g
    ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,fun _ _ hL hv => rsy_candidate hn.1 hL hv⟩

open Finset

/-- A prime power is charged only as many times as its base order fits in it. -/
def RSWWeight (o Q : ℕ) : ℕ := Nat.log o Q

theorem rsw_cost {o Q : ℕ} (ho : 1< o) (hq : o≤ Q) :
    0< RSWWeight o Q ∧ o^(RSWWeight o Q)≤ Q ∧ Q< o^(2*RSWWeight o Q) := by
  have h := Nat.log_pos ho hq
  exact ⟨h,Nat.pow_log_le_self _ (by omega),
    (Nat.lt_pow_succ_log_self ho Q).trans_le (Nat.pow_le_pow_right (by omega)
      (by unfold RSWWeight;omega))⟩

theorem rsw_coprime {ι : Type} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i≠j → Nat.Coprime (f i) (f j))
    (hd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hs (i : ι) (hi : i∈s) : i ∈ insert a s := mem_insert.mpr (Or.inr hi)
    have hc : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      apply Nat.Coprime.prod_right
      exact fun i hi => h _ (mem_insert_self a s) _ (hs i hi)
        (fun he => ha (he.symm ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self _ _))
      (ih (fun i hi j hj => h i (hs i hi) j (hs j hj)) (fun i hi => hd i (hs i hi)))

theorem rsw_weighted {ι κ : Type} [DecidableEq κ] (I : Finset ι) (U : Finset κ)
    (S : ι → Finset κ) (R : ι → ℕ) (o Q : κ → ℕ)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i≠j → Nat.Coprime (R i) (R j))
    (hs : ∀ i ∈ I, S i ⊆ U)
    (ho : ∀ z ∈ U, 1< o z ∧ o z≤ Q z)
    (hd : ∀ i ∈ I, ∀ z ∈ S i, R i ∣ o z) :
    (∏ i ∈ I, (R i)^(∑ z ∈ S i, RSWWeight (o z) (Q z))) ≤ ∏ z ∈ U, Q z := by
  let c := fun z => RSWWeight (o z) (Q z)
  calc
    _ = ∏ i ∈ I, ∏ z ∈ U, (if z∈S i then R i else 1)^(c z) := by
      refine prod_congr rfl (fun i hi => ?_)
      have he (z : κ) : (if z∈S i then R i else 1)^(c z) =
          if z∈S i then (R i)^(c z) else 1 := by
        by_cases hz : z∈S i <;> simp [hz]
      simp_rw [he]
      rw [←prod_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs i hi),
        prod_pow_eq_pow_sum]
    _ = ∏ z ∈ U, ∏ i ∈ I, (if z∈S i then R i else 1)^(c z) := prod_comm
    _ ≤ _ := by
      apply prod_le_prod'
      intro z hz
      rw [prod_pow,←prod_filter]
      have h1 := rsw_coprime (I.filter (fun i => z∈S i)) R (o z)
        (fun i hi j hj => hc _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1)
        (fun i hi => hd _ (mem_filter.mp hi).1 _ (mem_filter.mp hi).2)
      have h2 := ho z hz
      exact le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) h1) _)
        (rsw_cost h2.1 h2.2).2.1

def RSWSet (F k : ℕ) : Finset ℕ :=
  F.primeFactors.filter (fun p => ¬ p ∣ 3^k-1)

noncomputable def RSWMass (F k : ℕ) : ℕ :=
  ∑ z ∈ RSWSet F k, RSWWeight (orderOf (3:ZMod z)) (z^F.factorization z)

theorem rsw_unit {F L k z : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hz : z∈RSWSet F k) :
    1< orderOf (3:ZMod z) ∧ orderOf (3:ZMod z)≤ z^F.factorization z ∧
      orderOf (3:ZMod z) ∣ L ∧ ¬orderOf (3:ZMod z) ∣ k := by
  obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
  obtain ⟨hp,hd⟩ := (Nat.mem_primeFactors_of_ne_zero hf.ne').mp hz0
  have ht := (arc_order z L).mpr (dvd_trans hd hs)
  have hn := mt (arc_order z k).mp hz1
  have : NeZero z := ⟨hp.ne_zero⟩
  have hu : orderOf (3:ZMod z)≤ z := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using
      (orderOf_le_card : orderOf (3:ZMod z) ≤ Nat.card (ZMod z))
  have hj := (hp.dvd_iff_one_le_factorization hf.ne').mp hd
  refine ⟨?_,hu.trans ?_,ht,hn⟩
  · have hpos := Nat.pos_of_dvd_of_pos ht hl
    have hne : orderOf (3:ZMod z)≠1 := fun he => hn (by rw [he];exact one_dvd _)
    omega
  · simpa using (Nat.pow_le_pow_right hp.pos hj)

theorem rsw_subset {F B : ℕ} (hf : 0< F) (hb : B ∣ F)
    (U : Finset ℕ) (hu : U ⊆ F.primeFactors) (hn : ∀ z ∈ U, ¬ z ∣ B) :
    (∏ z ∈ U, z^F.factorization z) ∣ F/B := by
  have hb0 := Nat.pos_of_dvd_of_pos hb hf
  have hc := Nat.div_pos (Nat.le_of_dvd hf hb) hb0
  have he : B*(F/B)=F := Nat.mul_div_cancel' hb
  have hv : U ⊆ (F/B).primeFactors := by
    intro z hz
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactors_of_ne_zero hf.ne').mp (hu hz)
    apply (Nat.mem_primeFactors_of_ne_zero hc.ne').mpr
    exact ⟨hp,(hp.dvd_mul.mp (he.symm ▸ hd : z ∣ B*(F/B))).resolve_left (hn z hz)⟩
  have hk : (∏ z ∈ U, z^F.factorization z) = ∏ z ∈ U, z^(F/B).factorization z := by
    refine prod_congr rfl (fun z hz => ?_)
    have h := Nat.factorization_mul hb0.ne' hc.ne'
    rw [he] at h
    rw [h,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (hn z hz),zero_add]
  rw [hk]
  exact (prod_dvd_prod_of_subset _ _ (fun z => z^(F/B).factorization z) hv).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hc.ne').symm)

/-- The support sets may intersect. Their orders absorb the product of every
    direction represented at each prime, paying once for its full power. -/
theorem rsw_union {F L B C : ℕ} {ι : Type} (I : Finset ι) (k R : ι → ℕ)
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hb : B ∣ F)
    (hret : ∀ i ∈ I, B ∣ 3^(k i)-1)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i≠j → Nat.Coprime (R i) (R j))
    (hp : ∀ i ∈ I, 0< R i)
    (hd : ∀ i ∈ I, ∀ o : ℕ, o ∣ L → ¬o ∣ k i → R i ∣ o)
    (hw : ∀ i ∈ I, C ≤ RSWMass F (k i)) :
    let U := I.biUnion (fun i => RSWSet F (k i))
    let P := ∏ z ∈ U, z^F.factorization z
    (∏ i ∈ I, R i)^C ≤ P ∧ P ∣ F/B ∧ P ≤ F/B := by
  intro U P
  have hu (z : ℕ) (hz : z∈U) : z∈F.primeFactors ∧ ¬z ∣ B := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hz0,hz1⟩ := mem_filter.mp hz
    exact ⟨hz0,fun hd => hz1 (dvd_trans hd (hret i hi))⟩
  have h1 : P ∣ F/B := rsw_subset hf hb U (fun z hz => (hu z hz).1) (fun z hz => (hu z hz).2)
  refine ⟨?_,h1,Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd hf hb) (Nat.pos_of_dvd_of_pos hb hf)) h1⟩
  rw [←prod_pow]
  refine le_trans (b:=∏ i ∈ I, (R i)^(RSWMass F (k i)))
    (prod_le_prod' (fun i hi => Nat.pow_le_pow_right (hp i hi) (hw i hi))) ?_
  apply rsw_weighted I U (fun i => RSWSet F (k i)) R
    (fun z => orderOf (3:ZMod z)) (fun z => z^F.factorization z) hc
  · exact fun i hi z hz => mem_biUnion.mpr ⟨i,hi,hz⟩
  · intro z hz
    obtain ⟨i,_,hz⟩ := mem_biUnion.mp hz
    exact ⟨(rsw_unit hf hl hs hz).1,(rsw_unit hf hl hs hz).2.1⟩
  · intro i hi z hz
    have he := (rsw_unit hf hl hs hz).2.2
    exact hd i hi _ he.1 he.2

theorem rsw_direction {p L k j t o : ℕ} (hp : p.Prime) (hl : 0< L)
    (he : L=k*p^j) (ht : p^t ∣ k) (ho : o ∣ L) (hn : ¬o ∣ k) : p^(t+1) ∣ o := by
  have h0 := Nat.pos_of_dvd_of_pos ho hl
  have hk : 0< k := Nat.pos_of_dvd_of_pos (show k ∣ L by rw [he];exact dvd_mul_right _ _) hl
  have hd := (Nat.factorization_le_iff_dvd h0.ne' hl.ne').mpr ho
  have ht1 := (hp.pow_dvd_iff_le_factorization hk.ne').mp ht
  by_contra hh
  have hq := mt (hp.pow_dvd_iff_le_factorization h0.ne').mpr hh
  apply hn
  apply (Nat.factorization_le_iff_dvd h0.ne' hk.ne').mp
  intro z
  by_cases hz : z=p
  · subst z
    omega
  have h := hd z
  have hpos : 0< p := hp.pos
  rw [he,Nat.factorization_mul hk.ne' (by positivity),Finsupp.add_apply,
      hp.factorization_pow,Finsupp.single_eq_of_ne hz,add_zero] at h
  exact h

theorem rsw_cuts {F L B C : ℕ} (I : Finset ℕ) (k j t : ℕ → ℕ)
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hb : B ∣ F)
    (hp : ∀ p ∈ I, p.Prime)
    (he : ∀ p ∈ I, L=k p*p^(j p))
    (ht : ∀ p ∈ I, p^(t p) ∣ k p)
    (hret : ∀ p ∈ I, B ∣ 3^(k p)-1)
    (hw : ∀ p ∈ I, C ≤ RSWMass F (k p)) :
    (∏ p ∈ I, p^(t p+1))^C ≤ F/B := by
  have h2 := rsw_union I k (fun p => p^(t p+1)) hf hl hs hb hret
    (fun p hp' q hq hne =>
      (((Nat.coprime_primes (hp p hp') (hp q hq)).mpr hne).pow_left _).pow_right _)
    (fun p h => pow_pos (hp p h).pos _)
    (fun p h _ => rsw_direction (hp p h) hl (he p h) (ht p h)) hw
  exact h2.1.trans h2.2.2

/-- One local condition per prime power implies a uniform period-quotient
    bound. The exceptional exponents are absorbed by a fixed positive D. -/
theorem rsw_quotient {F L B C D N : ℕ}
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hb : B ∣ F)
    (hd : 0< D) (hn : 0< N)
    (hw : ∀ p : ℕ, p.Prime → D.factorization p< N.factorization p →
      ∃ k j : ℕ, L=k*p^j ∧ p^(N.factorization p-D.factorization p-1) ∣ k ∧
        B ∣ 3^k-1 ∧ C≤ RSWMass F k) :
    N^C ≤ D^C*(F/B) := by
  classical
  let I := N.primeFactors.filter (fun p => D.factorization p< N.factorization p)
  let t := fun p => N.factorization p-D.factorization p-1
  let P := ∏ p ∈ I, p^(t p+1)
  have hp (p : ℕ) (h : p∈I) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hm (p : ℕ) (h : p∈I) := hw p (hp p h) (mem_filter.mp h).2
  choose! k j he ht hr hc using hm
  have h1 : P^C ≤ F/B := rsw_cuts I k j t hf hl hs hb hp he ht hr hc
  have hP : 0< P := prod_pos (fun p h => pow_pos (hp p h).pos _)
  have h2 : N ∣ D*P := by
    refine (Nat.factorization_le_iff_dvd hn.ne' (by positivity)).mp ?_
    intro p
    rw [Nat.factorization_mul hd.ne' hP.ne',Finsupp.add_apply]
    by_cases h : D.factorization p< N.factorization p
    · have hp0 : p.Prime := by
        by_contra hn'
        rw [Nat.factorization_eq_zero_of_not_prime N hn'] at h
        omega
      have hx : p∈I := mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hn.ne').mpr
        ⟨hp0,(hp0.dvd_iff_one_le_factorization hn.ne').mpr (by omega)⟩,h⟩
      have hy : p^(t p+1) ∣ P := dvd_prod_of_mem (fun z => z^(t z+1)) hx
      have hz := (hp0.pow_dvd_iff_le_factorization hP.ne').mp hy
      unfold t at hz
      omega
    omega
  have h3 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hd hP) h2) C
  rw [mul_pow] at h3
  exact h3.trans (Nat.mul_le_mul_left _ h1)

/-- Choosing j = 1 + floor(log_p T) makes the local hypothesis uniform.
    The fixed loss comes from (T^2)!, independent of the number of cuts. -/
theorem rsw_uniform {F L B C T d N : ℕ}
    (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) (hb : B ∣ F)
    (ht : 2≤ T) (he : L=d*N) (hr : B ∣ 3^d-1)
    (hw : ∀ p j k : ℕ, p.Prime → 0< j → 0< k → L=k*p^j →
      T< p^j → p^(j-1) ∣ k → (p=2 → 2 ∣ k) → C≤ RSWMass F k) :
    N^C ≤ (Nat.factorial (T^2))^C*(F/B) := by
  have hn : 0< N := Nat.pos_of_dvd_of_pos (show N ∣ L by rw [he]; exact dvd_mul_left _ _) hl
  have hd := Nat.factorial_pos (T^2)
  apply rsw_quotient hf hl hs hb hd hn
  intro p hp ha
  let b := Nat.log p T
  have hp0 := hp.pos
  have hpow : p^b≤ T := Nat.pow_log_le_self _ (by omega)
  have hm : 2*b≤ (Nat.factorial (T^2)).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hd.ne').mp
    apply Nat.dvd_factorial (by positivity)
    rw [mul_comm 2 b,pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have hj : p^(b+1) ∣ N := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  obtain ⟨A,hA⟩ := hj
  have hA0 : 0< A := Nat.pos_of_dvd_of_pos (show A ∣ N by rw [hA];exact dvd_mul_left _ _) hn
  have hk : L=d*A*p^(b+1) := by rw [he,hA];ring
  have hk0 := Nat.pos_of_dvd_of_pos (show d*A ∣ L by rw [hk]; exact dvd_mul_right _ _) hl
  have hpowA (t : ℕ) (h : t+(b+1)≤ N.factorization p) : p^t ∣ d*A := by
    apply dvd_mul_of_dvd_right
    apply (hp.pow_dvd_iff_le_factorization hA0.ne').mpr
    rw [hA,Nat.factorization_mul (by positivity) hA0.ne',Finsupp.add_apply,
      Nat.factorization_pow_self hp] at h
    omega
  refine ⟨d*A,b+1,hk,hpowA _ (by omega),
    dvd_trans hr (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_right _ _)),?_⟩
  apply hw p (b+1) _ hp (by omega) hk0 hk (Nat.lt_pow_succ_log_self hp.one_lt T)
  · exact hpowA _ (by omega)
  · intro h2
    have hb1 : 0< b := Nat.log_pos hp.one_lt (by omega)
    have h1 := hpowA 1 (by omega)
    simpa [h2] using h1

open Finset

def RSXOutside (F k : ℕ) : ℕ := ∏ z ∈ RSWSet F k, z^F.factorization z

theorem rsx_fermat {p a b : ℕ} (hp : p.Prime) (hd : p ∣ 3^(b*p^a)-1) :
    p ∣ 3^b-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := orderOf_dvd_iff_pow_eq_one.mp ((arc_order p _).mpr hd)
  have ht (x : ZMod p) (i : ℕ) : x^(p^i)=x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [pow_mul,ht] at h
  exact (arc_order p _).mp (orderOf_dvd_iff_pow_eq_one.mpr h)

theorem rsx_slope {p k j : ℕ} (hp : p.Prime) (hk : 0< k)
    (hpk : p^(j-1) ∣ k) (hd : p ∣ 3^k-1) :
    j ≤ (3^(2*k)-1).factorization p := by
  obtain ⟨b,hb⟩ := hpk
  have hb0 := Nat.pos_of_dvd_of_pos (show b ∣ k by rw [hb];exact dvd_mul_left _ _) hk
  have hb1 : k=b*p^(j-1) := hb.trans (mul_comm _ _)
  have h0 := rsx_fermat hp (b:=b) (a:=j-1) (by rw [←hb1]; exact hd)
  have h1 := rsy_val hp hb0 (pow_pos hp.pos (j-1)) h0
  rw [mul_assoc,←hb1,Nat.factorization_pow_self hp] at h1
  have hs : 0<3^(2*b)-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have h2 := (hp.dvd_iff_one_le_factorization hs.ne').mp (dvd_trans h0
    (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _)))
  omega

theorem rsx_inside {F L p j k z : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hz : z.Prime) (hd : z ∣ 3^k-1) :
    z^F.factorization z ∣ (3^(2*k)-1)^2 := by
  have hp0 := hp.pos
  have h1 := rsy_val hz hk (pow_pos hp.pos j) hd
  rw [mul_assoc,← he] at h1
  have h2 : (p^j).factorization z≤ (3^(2*k)-1).factorization z := by
    by_cases h : z=p
    · subst z
      rw [Nat.factorization_pow_self hp]
      exact rsx_slope hp hk ht hd
    rw [hp.factorization_pow,Finsupp.single_eq_of_ne h]
    exact Nat.zero_le _
  have hl : 0< L := by rw [he];positivity
  have h3 : 0<3^(2*L)-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have h4 : 0<3^(2*k)-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have h5 := (Nat.factorization_le_iff_dvd hf.ne' h3.ne').mpr
    (dvd_trans hs (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _))) z
  apply (hz.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem rsx_split {F L p j k : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k) :
    F ∣ (3^(2*k)-1)^2*RSXOutside F k := by
  have h (z : ℕ) (hz : z∈F.primeFactors) := Nat.prime_of_mem_primeFactors hz
  refine dvd_trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hf.ne'))
    (rsw_coprime _ _ _ ?_ ?_)
  · exact fun z hz w hw hne =>
      (((Nat.coprime_primes (h z hz) (h w hw)).mpr hne).pow_left _).pow_right _
  intro z hz
  by_cases hd : z ∣ 3^k-1
  · exact dvd_mul_of_dvd_left (rsx_inside hf hs hp hk he ht (h z hz) hd) _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun w => w^F.factorization w)
    (show z∈RSWSet F k from mem_filter.mpr ⟨hz,hd⟩)) _

theorem rsx_mass {F L k : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1) :
    RSXOutside F k ≤ L^(2*RSWMass F k) := by
  unfold RSXOutside RSWMass
  rw [Finset.mul_sum,←prod_pow_eq_pow_sum]
  refine prod_le_prod' (fun z hz => ?_)
  obtain ⟨ho,hq,h1,_⟩ := rsw_unit hf hl hs hz
  exact le_trans (rsw_cost ho hq).2.2.le (Nat.pow_le_pow_left (Nat.le_of_dvd hl h1) _)

theorem rsx_large {F k p j z : ℕ} (hf : 0< F) (hs : F ∣ 3^(k*p^j)-1)
    (hp : p.Prime) (hk : 0< k) (hj : 0< j) (ht : p^(j-1) ∣ k)
    (hz : z.Prime) (hd : z ∣ RSXOutside F k) :
    z ∈ RSWSet F k ∧ p^j ∣ orderOf (3:ZMod z) ∧ p^j≤ z := by
  obtain ⟨w,hw,hw'⟩ := (hz.prime.dvd_finsetProd_iff (S:=RSWSet F k) (fun w => w^F.factorization w)).mp hd
  have hpw := Nat.prime_of_mem_primeFactors (mem_filter.mp hw).1
  have he := (Nat.prime_dvd_prime_iff_eq hz hpw).mp (hz.dvd_of_dvd_pow hw')
  subst w
  have hl := Nat.mul_pos hk (pow_pos hp.pos j)
  obtain ⟨_,_,ho,hn⟩ := rsw_unit hf hl hs hw
  have h1 := rsw_direction hp hl rfl ht ho hn
  rw [Nat.sub_add_cancel hj] at h1
  have : NeZero z := ⟨hz.ne_zero⟩
  have h2 : orderOf (3:ZMod z)≤ z := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using
      (orderOf_le_card : orderOf (3:ZMod z) ≤ Nat.card (ZMod z))
  exact ⟨hw,h1,(Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ho hl) h1).trans h2⟩

theorem rsx_size {F L p j k : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k) :
    F^2 ≤ 2^(16*k) * L^(4*RSWMass F k) := by
  have hp0 := hp.pos
  have hl : 0< L := by rw [he];positivity
  have h1 := rsx_split hf hs hp hk he ht
  have h2 : 0<3^(2*k)-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have hu : 0< RSXOutside F k := by
    apply prod_pos
    exact fun z hz => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hz).1).pos _
  have h3 := Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) h1) 2
  rw [mul_pow,←pow_mul] at h3
  apply le_trans h3 (Nat.mul_le_mul ?_ ?_)
  · calc
      _ ≤ ((2^2)^(2*k))^(2*2) := Nat.pow_le_pow_left
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide : 3≤ (2:ℕ)^2) _)) _
      _ = _ := by rw [←pow_mul,←pow_mul];ring_nf
  · have h4 := Nat.pow_le_pow_left (rsx_mass (k:=k) hf hl hs) 2
    rw [←pow_mul,show 2*RSWMass F k*2=4*RSWMass F k by ring] at h4
    exact h4

theorem rsx_growth {a : ℕ} (ha : 6≤ a) : (a+1)^2 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ 2 x]
    nlinarith

theorem rsx_small {F L p j k C : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hbig : 256≤ p^j) (hlarge : (64*C+6)^2≤ L) (hc : RSWMass F k≤ C) :
    F^2 ≤ 2^(L/8) := by
  let a := Nat.sqrt L
  have ha : 64*C+6≤ a := Nat.le_sqrt.mpr (by rwa [←sq])
  have h2 : a^2≤ L := by rw [sq];exact Nat.sqrt_le _
  have h3 : L≤ (a+1)^2 := (Nat.lt_succ_sqrt _).le.trans (by rw [sq])
  have h4 := Nat.mul_le_mul_right a (show 64*RSWMass F k≤ a by omega)
  have h5 : 256*k≤ L := by rw [he,mul_comm k];exact Nat.mul_le_mul_right _ hbig
  have h6 := h3.trans (rsx_growth (by omega))
  refine (rsx_size hf hs hp hk he ht).trans ?_
  refine (Nat.mul_le_mul_left (2^(16*k))
    (Nat.pow_le_pow_left h6 (4*RSWMass F k))).trans ?_
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [sq] at h2
  rw [mul_assoc] at h4
  rw [show a*(4*RSWMass F k)=4*(RSWMass F k*a) by ring]
  omega

theorem rsx_cancel {M V W : ℕ} (hm : 0< M) (hd : M ∣ V*W) :
    M/Nat.gcd M V ∣ W := by
  let D := Nat.gcd M V
  have hD : 0< D := Nat.gcd_pos_of_pos_left _ hm
  have h1 := Nat.coprime_div_gcd_div_gcd hD
  apply h1.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hD
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right M V),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left M V)]
  exact hd

theorem rsx_phase {F L p j k M V : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hm : 0< M) (hM : M ∣ F^2) (hv : (3^(2*k)-1)^4 ∣ V) :
    M/Nat.gcd M V ∣ (RSXOutside F k)^2 := by
  apply rsx_cancel hm
  have h1 := pow_dvd_pow_of_dvd (rsx_split hf hs hp hk he ht) 2
  rw [mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide] at h1
  exact dvd_trans hM (dvd_trans h1 (mul_dvd_mul hv dvd_rfl))

theorem rsx_tail {F L p j k M V : ℕ} (hf : 0< F) (hs : F ∣ 3^L-1)
    (hp : p.Prime) (hk : 0< k) (hj : 0< j) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hm : 0< M) (hM : M ∣ F^2) (hv : (3^(2*k)-1)^4 ∣ V) :
    let W := M/Nat.gcd M V
    W ∣ (RSXOutside F k)^2 ∧ W≤ L^(4*RSWMass F k) ∧
    ∀ z : ℕ, z.Prime → z ∣ W → z∈RSWSet F k ∧
      p^j ∣ orderOf (3:ZMod z) ∧ p^j≤ z := by
  intro W
  have h1 := rsx_phase hf hs hp hk he ht hm hM hv
  have hl : 0< L := by rw [he];exact Nat.mul_pos hk (pow_pos hp.pos _)
  have hu : 0< RSXOutside F k := by
    apply prod_pos
    exact fun z hz => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hz).1).pos _
  have h2 := Nat.pow_le_pow_left (rsx_mass (k:=k) hf hl hs) 2
  rw [←pow_mul,show 2*RSWMass F k*2=4*RSWMass F k by ring] at h2
  refine ⟨h1,(Nat.le_of_dvd (by positivity) h1).trans h2,?_⟩
  intro z hz hd
  exact rsx_large hf (by rwa [←he]) hp hk hj ht hz (hz.dvd_of_dvd_pow (dvd_trans hd h1))

/-- Any subproduct with small single-prime orders is small. -/
theorem rsx_part {F L k D H : ℕ} (hf : 0< F) (hl : 0< L) (hs : F ∣ 3^L-1)
    (hd : 0< D) (hm : D ∣ F^2) (hH : 0< H)
    (hh : ∀ z : ℕ, z.Prime → z ∣ D → z∈RSWSet F k ∧ orderOf (3:ZMod z)≤ H) :
    D.primeFactors.card ≤ RSWMass F k ∧ D ≤ H^(4*RSWMass F k) := by
  have h1 (z : ℕ) (hz : z∈D.primeFactors) :=
    hh z (Nat.prime_of_mem_primeFactors hz) (Nat.dvd_of_mem_primeFactors hz)
  let c := fun z : ℕ => RSWWeight (orderOf (3:ZMod z)) (z^F.factorization z)
  have hsub : D.primeFactors ⊆ RSWSet F k := fun z hz => (h1 z hz).1
  have hsum : (∑ z ∈ D.primeFactors, c z) ≤ RSWMass F k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hlo (z : ℕ) (hz : z∈D.primeFactors) : 0< c z := by
    obtain ⟨ho,hq,_⟩ := rsw_unit hf hl hs (hsub hz)
    exact (rsw_cost ho hq).1
  constructor
  · refine le_trans ?_ hsum
    simpa using (sum_le_sum (s:=D.primeFactors) (f:=fun _ => (1:ℕ)) (g:=c) hlo)
  have h2 := (Nat.factorization_le_iff_dvd hd.ne' (by positivity)).mpr hm
  have h3 := Nat.pow_le_pow_right hH (Nat.mul_le_mul_left 4 hsum)
  refine le_trans ?_ h3
  rw [Finset.mul_sum,←prod_pow_eq_pow_sum]
  apply le_trans (Nat.prod_primeFactors_pow_factorization hd.ne').le
  apply prod_le_prod'
  intro z hz
  have h4 := h2 z
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h4
  obtain ⟨ho,hq,_⟩ := rsw_unit hf hl hs (hsub hz)
  have h5 : z^F.factorization z < H^(2*c z) :=
    (rsw_cost ho hq).2.2.trans_le (Nat.pow_le_pow_left (h1 z hz).2 _)
  refine le_trans (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hz).pos h4) ?_
  rw [mul_comm 2 (F.factorization z),pow_mul,show 4*c z=2*c z*2 by ring,pow_mul H _ 2]
  exact Nat.pow_le_pow_left h5.le _

open Finset

/-- The same step d is used throughout. The product of the selected
    multipliers bounds one common return time for the upper divisibility. -/
def RSITrace (Q c n d r D B : ℕ) [NeZero Q] : Prop :=
  ∃ z t b : ℕ, 0< b ∧ b≤ D ∧ (3^d-1)^r ∣ z ∧
    z ∣ c*3^t*(3^(b*d)-1)^r ∧ RSEBias Q z n B

theorem rsi_step {Q c n d r D B J : ℕ} [NeZero Q] (hn : 0< n) (hB : 0< B)
    (hJ : J=4*B^2) (hd : 8*B*J*d≤ n) (h : RSITrace Q c n d r D B) :
    RSITrace Q c n d (r+1) (J*D) J := by
  obtain ⟨z,t,b,hb,hb',hl,hu,hz⟩ := h
  obtain ⟨s,k,hs,hs',hw⟩ := rse_diff hn hB hJ hz hd
  have he : b*d ∣ s*b*d := by rw [mul_assoc];exact dvd_mul_left _ _
  have he' : s*d ∣ s*b*d := by rw [mul_right_comm];exact dvd_mul_right _ _
  have h1 := Nat.pow_sub_one_dvd_pow_sub_one 3 he
  have h2 := Nat.pow_sub_one_dvd_pow_sub_one 3 he'
  refine ⟨_,t+k,s*b,by positivity,Nat.mul_le_mul hs'.le hb',?_,?_,hw⟩
  · rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hl _)
      (Nat.pow_sub_one_dvd_pow_sub_one 3 (dvd_mul_left _ _))
  rw [pow_succ (3^(s*b*d)-1)]
  rw [←mul_assoc (c*3^(t+k))]
  refine mul_dvd_mul ?_ h2
  rw [pow_add,←mul_assoc c,mul_right_comm _ (3^k)]
  exact mul_dvd_mul (dvd_trans hu (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd h1 _))) dvd_rfl

theorem rsi_four {Q n d c : ℕ} [NeZero Q] (hn : 0< n) (hd : 2^86*d≤ n)
    (hb : RSEBias Q c n 3) :
    RSITrace Q c n d 4 (2^100) 46221064723759104 := by
  have h0 : RSITrace Q c n d 0 1 3 := by
    refine ⟨c,0,1,by decide,le_rfl,by simp,by simp,hb⟩
  have h1 := rsi_step (J:=36) hn (by decide) (by decide) (by omega) h0
  have h2 := rsi_step (J:=5184) hn (by decide) (by decide) (by omega) h1
  have h3 := rsi_step (J:=107495424) hn (by decide) (by decide) (by omega) h2
  have h4 := rsi_step (J:=46221064723759104) hn (by decide) (by decide) (by omega) h3
  obtain ⟨z,t,b,hb,hb',hu,hv,hw⟩ := h4
  exact ⟨z,t,b,hb,hb'.trans (by decide),hu,hv,hw⟩

/-- A common interface for the original orbit and both even-length
    central fractions. No square or parity hypothesis is built into it. -/
structure RSISource (F M L c : ℕ) : Prop where
  pos : 0< F
  len : 0< L
  period : orderOf (3:ZMod F)=L
  lower : F ∣ M
  upper : M ∣ F^2
  unit : c.Coprime M
  arc : 512≤ L → M≤2^(L/8) → ∀ i<2*(L/8), 2*((c*3^i)%M)≤ M

theorem rsi_period {F M L c : ℕ} (h : RSISource F M L c) {k : ℕ} (hk : 0< k)
    (he : F^2 ∣ (3^k-1)^4) : L≤2^71*k := by
  have h1 := rsu_period (d:=3) h.pos hk h.period.ge h.lower
    (dvd_trans h.upper he) h.unit h.arc
  exact le_trans h1 (Nat.mul_le_mul_right _ (by decide : RSUWindow 3≤2^71))

theorem rsi_survive {F M L c b f t V : ℕ} (h : RSISource F M L c)
    (hb0 : 0< b) (hb : 2^144*b< L) (hf : f=1 ∨ f=2)
    (hv : V ∣ f*c*3^t*(3^b-1)^4) :
    ∃ z : ℕ, z.Prime ∧ z≠2 ∧ z ∣ F ∧ ¬z ∣ V ∧ z ∣ M/Nat.gcd M V := by
  have hs := (arc_order F L).mp (dvd_of_eq h.period)
  have hc := h.unit.of_dvd_right h.lower
  have hd : 2^144*Nat.gcd b L< L := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.gcd_le_left L hb0)) hb
  obtain ⟨z,hz,hz2,hzf,hzv,_⟩ :=
    rsy_product (t:=t) (range 4) (fun _ => b) h.pos h.len hs hc
      (fun _ => rsi_period h) hd (fun _ _ => dvd_rfl) hf
  have hn : ¬z ∣ V := by
    intro hz'
    apply hzv
    simpa only [prod_const,card_range] using dvd_trans hz' hv
  have hc' := (hz.coprime_iff_not_dvd.mpr hn).of_dvd_right (Nat.gcd_dvd_right M V)
  refine ⟨z,hz,hz2,hzf,hn,hc'.dvd_of_dvd_mul_left ?_⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact dvd_trans hzf h.lower

/-- Explicit output of four differences. Every divisor supported on
    primes of order at most H is controlled, including its multiplicities. -/
def RSIPacket (J L C W a : ℕ) : Prop :=
  J≤ W ∧ W≤ L^(4*C) ∧ Nat.Coprime 3 W ∧ a.Coprime W ∧
  (∀ z : ℕ, z.Prime → z ∣ W → J ∣ orderOf (3:ZMod z) ∧ J≤ z) ∧
  (∀ D H : ℕ, 0< D → D ∣ W → 0< H →
    (∀ z : ℕ, z.Prime → z ∣ D → orderOf (3:ZMod z)≤ H) →
    D.primeFactors.card≤ C ∧ D≤ H^(4*C)) ∧
  ∃ h : NeZero W, @RSEBias W a (L/8) 46221064723759104 h

theorem rsi_trace {F M L c k p j C : ℕ} (h : RSISource F M L c)
    (hp : p.Prime) (hk : 0< k) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hbig : 2^245< p^j) (hlarge : (64*C+6)^2≤ L) (hc : RSWMass F k≤ C) :
    ∃ f : ℕ, (f=1 ∨ f=2) ∧ ∃ hM : NeZero M,
      @RSITrace M (f*c) (L/8) (2*k) 4 (2^100) 46221064723759104 hM := by
  have hs := (arc_order F L).mp (dvd_of_eq h.period)
  have hF := h.pos
  have hm := Nat.pos_of_dvd_of_pos h.upper (pow_pos hF _)
  have : NeZero M := ⟨hm.ne'⟩
  have h1 := rsx_small hF hs hp hk he ht (by omega) hlarge hc
  have h2 := (Nat.le_of_dvd (by positivity) h.upper).trans h1
  have h3 := Nat.mul_le_mul_left k hbig.le
  rw [←he] at h3
  obtain ⟨f,hf,hf',hb⟩ := rse_select (h.arc (by omega) h2)
  exact ⟨f,by omega,by assumption,rsi_four (by omega) (by omega) hb⟩

theorem rsi_packet {F M L c k p j C : ℕ} (h : RSISource F M L c)
    (hp : p.Prime) (hk : 0< k) (hj : 0< j) (he : L=k*p^j) (ht : p^(j-1) ∣ k)
    (hbig : 2^245< p^j) (hlarge : (64*C+6)^2≤ L) (hc : RSWMass F k≤ C) :
    ∃ W a : ℕ, RSIPacket (p^j) L C W a := by
  obtain ⟨f,hf,hM,V,t,b,hb,hb',hd,hu,hbias⟩ := rsi_trace h hp hk he ht hbig hlarge hc
  have hs := (arc_order F L).mp (dvd_of_eq h.period)
  have hF := h.pos
  have hl := h.len
  have hm : 0< M := NeZero.pos M
  have hbb : 2^144*(b*(2*k))< L := by
    have h1 := Nat.mul_le_mul_right (2*k) hb'
    have h2 := Nat.mul_lt_mul_of_pos_left hbig hk
    rw [←he] at h2
    omega
  obtain ⟨z,hz,_,_,_,hzW⟩ := rsi_survive h (by positivity) hbb hf hu
  let G := Nat.gcd M V
  let W := M/G
  let a := V/G
  have hG : 0< G := Nat.gcd_pos_of_pos_left _ hm
  have hW : 0< W := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)) hG
  have : NeZero W := ⟨hW.ne'⟩
  have heM : G*W=M := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have heV : G*a=V := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hco : a.Coprime W := (Nat.coprime_div_gcd_div_gcd hG).symm
  have hWM : W ∣ F^2 := dvd_trans (heM ▸ dvd_mul_left W G : W ∣ M) h.upper
  have h3 : Nat.Coprime 3 F := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h3
    have := dvd_trans h3 hs
    have h0 := dvd_pow_self 3 hl.ne'
    have h1 : 0< (3:ℕ)^L := by positivity
    omega
  obtain ⟨_,hsize,hsup⟩ := rsx_tail hF hs hp hk hj he ht hm h.upper hd
  have hlow := (hsup _ hz hzW).2.2.trans (Nat.le_of_dvd hW hzW)
  refine ⟨W,a,hlow,hsize.trans (Nat.pow_le_pow_right hl (Nat.mul_le_mul_left 4 hc)),
    (h3.pow_right 2).of_dvd_right hWM,hco,
    fun z hz hd => (hsup z hz hd).2,?_,⟨‹NeZero W›,?_⟩⟩
  · intro D H hD hd hH hor
    obtain ⟨h1,h2⟩ := rsx_part (k:=k) hF hl hs hD (dvd_trans hd hWM) hH
      (fun z hz hzd => ⟨(hsup z hz (dvd_trans hzd hd)).1,hor z hz hzd⟩)
    exact ⟨h1.trans hc,h2.trans (Nat.pow_le_pow_right hH (Nat.mul_le_mul_left 4 hc))⟩
  unfold RSEBias at hbias ⊢
  rw [←rse_reduce hG heM.symm heV.symm]
  exact hbias

/-- The analytic statement still required for a uniform bound at weight C. -/
def RSIThreshold (C T : ℕ) : Prop :=
  ∀ J L W a : ℕ, RSIPacket J L C W a → J≤ T

def RSIMargin (C T : ℕ) : ℕ := max (2^245) (max ((64*C+6)^2) T)

theorem rsi_local {F M L c C T : ℕ} (h : RSISource F M L c)
    (ha : RSIThreshold C T) {p j k : ℕ} (hp : p.Prime) (hj : 0< j) (hk : 0< k)
    (he : L=k*p^j) (hn : RSIMargin C T< p^j) (ht : p^(j-1) ∣ k) :
    C< RSWMass F k := by
  unfold RSIMargin at hn
  have h1 : p^j≤ L := by rw [he];exact Nat.le_mul_of_pos_left _ hk
  by_contra! hc
  obtain ⟨W,a,hp'⟩ := rsi_packet h hp hk hj he ht (by omega) (by omega) hc
  have := ha _ _ _ _ hp'
  omega

theorem rsi_uniform {F M L c C T B d N : ℕ} (h : RSISource F M L c)
    (ha : RSIThreshold C T) (hb : B ∣ F) (he : L=d*N) (hr : B ∣ 3^d-1) :
    N^(C+1) ≤ (Nat.factorial ((RSIMargin C T)^2))^(C+1)*(F/B) := by
  have hs := (arc_order F L).mp (dvd_of_eq h.period)
  apply rsw_uniform h.pos h.len hs hb (by unfold RSIMargin;omega) he hr
  exact fun _ _ _ hp hj hk he' hn ht _ => rsi_local h ha hp hj hk he' hn ht

theorem rsi_relative {F M L c C T : ℕ} (h : RSISource F M L c)
    (ha : RSIThreshold C T) {B : ℕ} (hb : B ∣ F) :
    (L/orderOf (3:ZMod B))^(C+1) ≤ (Nat.factorial ((RSIMargin C T)^2))^(C+1)*(F/B) := by
  have hs := (arc_order F L).mp (dvd_of_eq h.period)
  have hd := (arc_order B L).mpr (dvd_trans hb hs)
  exact rsi_uniform h ha hb (Nat.mul_div_cancel' hd).symm
    ((arc_order B _).mp dvd_rfl)

theorem rsi_absolute {F M L c C T : ℕ} (h : RSISource F M L c)
    (ha : RSIThreshold C T) :
    L^(C+1) ≤ (Nat.factorial ((RSIMargin C T)^2))^(C+1)*F := by
  simpa only [Nat.div_one] using
    (rsi_uniform h ha (one_dvd F) (one_mul L).symm (one_dvd _))

theorem rsi_zero : RSIThreshold 0 1 := by
  intro J L W a h
  exact h.1.trans (by simpa using h.2.1)

/-- Rotating any legal word keeps the corresponding fraction in the
    lower half of the circle. No reduced-denominator parity is assumed. -/
theorem rso_arc {L X S : ℕ} (hs : 3^L=S+1) (hx : 2*X<3^L)
    (hw : MirrorDigits L X) (i : ℕ) (hi : i≤ L) :
    2*((X*3^i)%S)≤ S := by
  let t := L-i
  let a := X/3^t
  let b := X%3^t
  have he : 3^t*3^i=S+1 := by rw [←pow_add,Nat.sub_add_cancel hi,hs]
  have hb : 2*b<3^t := hw t (Nat.sub_le _ _)
  have ha : 2*a<3^i := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤ (3:ℕ)^t)
    have hg : 3^t*a ≤ X := Nat.mul_div_le _ _
    rw [he,←hs]
    nlinarith only [hx,hg]
  have h1 : 2*(a+b*3^i)≤ S := by
    have h2 := Nat.mul_le_mul_right (3^i) (show 2*b+1≤3^t by omega)
    rw [he] at h2
    nlinarith only [h2,ha]
  have h2 : X*3^i=a+b*3^i+S*a := by
    calc
      _ = (b+3^t*a)*3^i := by rw [show b+3^t*a=X from Nat.mod_add_div _ _]
      _ = _ := by rw [add_mul,mul_right_comm (3^t) a,he];ring
  rw [h2,Nat.add_mul_mod_self_left]
  exact (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)).trans h1

theorem rso_reduce {L X S : ℕ} (hs : 3^L=S+1) (hx : 2*X<3^L)
    (hw : MirrorDigits L X) (hS : 0< S) (i : ℕ) (hi : i≤ L) :
    2*((RSFNum S X*3^i)%RSFDen S X)≤ RSFDen S X := by
  have h := rso_arc hs hx hw i hi
  have hg := Nat.gcd_pos_of_pos_left X hS
  obtain ⟨_,_,he,he',_⟩ := rsf_reduce (V:=X) hS
  apply le_of_mul_le_mul_left _ hg
  rw [mul_left_comm,←Nat.mul_mod_mul_left,←mul_assoc,he',he]
  exact h

theorem rso_period {u v q g L : ℕ} (hq : 0< q) (hg : 0< g)
    (hu : u.Coprime v) (hv : v^2=u^2+q) (hs : 3^L=2*q*g^2+1)
    (ho : orderOf (3:ZMod q)=L) :
    let F := RSFDen (2*q*g^2) ((g*u)^2)
    q ∣ F ∧ F ∣ 2*q ∧ orderOf (3:ZMod F)=L := by
  let S := 2*q*g^2
  let X := (g*u)^2
  let c := RSFNum S X
  intro F
  have hS : 0< S := by unfold S;positivity
  obtain ⟨_,hc,he,he',_⟩ := rsf_reduce (V:=X) hS
  have heq : F*u^2=c*(2*q) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0< g^2)
    calc
      _ = F*X := by unfold X;ring
      _ = c*S := by
        change RSFDen S X*X=RSFNum S X*S
        calc
          _ = RSFDen S X*(Nat.gcd S X*RSFNum S X) := by rw [he']
          _ = RSFNum S X*(Nat.gcd S X*RSFDen S X) := by ring
          _ = _ := by rw [he]
      _ = _ := by unfold S;ring
  have h1 : q ∣ F := (cop_den hu hv).symm.dvd_of_dvd_mul_right
    (by rw [heq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h2 : F ∣ 2*q := hc.symm.dvd_of_dvd_mul_left (by rw [←heq];exact dvd_mul_right _ _)
  have h3 : F ∣ 3^L-1 := by rw [hs,Nat.add_sub_cancel];exact dvd_mul_of_dvd_left h2 _
  refine ⟨h1,h2,Nat.dvd_antisymm ((arc_order _ _).mpr h3) ?_⟩
  rw [←ho]
  exact (arc_order _ _).mpr (dvd_trans h1 ((arc_order F _).mp dvd_rfl))

/-- The original fraction works for both parities. Its denominator is
    between q and 2q in divisibility order. -/
theorem rso_word {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) :
    let S := 2*q*g^2
    let X := (g*u)^2
    let F := RSFDen S X
    q ∣ F ∧ F ∣ 2*q ∧ RSISource F F L (RSFNum S X) := by
  intro S X F
  obtain ⟨_,hu,hv,hg,_,hx,hs,_⟩ := cover_data hc
  have hl : 0< L := hL ▸ period_pos (cover_data hc)
  have hq : 0< q := by omega
  rw [hL] at hs
  have ht : 2*X<3^L := by
    unfold X
    rw [mul_pow,hs]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hx (by positivity : 0< g^2)]
  have hw := (mirror_root_digits hc.1 hL.symm).mpr (by rw [←hL];exact hc.2)
  obtain ⟨h1,h2,h3⟩ := rso_period hq hg hu hv hs hL
  have hS : 0< S := by unfold S;positivity
  obtain ⟨hF,hK,_⟩ := rsf_reduce (V:=X) hS
  exact ⟨h1,h2,hF,hl,h3,dvd_rfl,dvd_pow_self _ (by decide),hK,
    fun _ _ i hi => rso_reduce hs ht hw hS i (by omega)⟩

theorem rso_central {u v q g h V : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h) (hv : V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) :
    let S := 2*(g^2*q)
    let F := RSFDen S V
    RSISource F (F^2) (2*h) ((RSFNum S V)^2) := by
  obtain ⟨hd,ho,_,hx,_⟩ := rsh_candidate hc hL hv
  have hl : 0<2*h := hL ▸ period_pos (cover_data hc)
  have hr : 3^(2*h)=(3^h)^2 := by rw [mul_comm 2 h,pow_mul]
  refine ⟨hd.pos,hl,ho,dvd_pow_self _ (by decide),dvd_rfl,
    (hd.unit.pow_left 2).pow_right 2,?_⟩
  intro hh hf
  apply rsk_transfer rfl hh hd.pos hf hx
  · rw [hr];exact hd.upper
  rw [hr];exact hd.lower

def RSOMult (C T : ℕ) : ℕ := (Nat.factorial ((RSIMargin C T)^2))^(C+1)

theorem rso_relative {u v q g L C T B : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) (ha : RSIThreshold C T) (hb : B ∣ q) :
    (L/orderOf (3:ZMod B))^(C+1) ≤ RSOMult C T*(2*(q/B)) := by
  obtain ⟨h1,h2,h3⟩ := rso_word hc hL
  have hq : 0< q := by have := (cover_data hc).2.2.2.2.2.1;omega
  have hb0 := Nat.pos_of_dvd_of_pos hb hq
  apply le_trans (rsi_relative h3 ha (dvd_trans hb h1))
  apply Nat.mul_le_mul_left
  apply le_of_mul_le_mul_left _ hb0
  rw [Nat.mul_div_cancel' (dvd_trans hb h1),mul_left_comm B,Nat.mul_div_cancel' hb]
  exact Nat.le_of_dvd (by positivity) h2

theorem rso_half {u v q g h d e C T : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v)) (hd : d ∣ 3^h-1)
    (ha : RSIThreshold C T) :
    (2*h)^(C+1) < RSOMult C T*(16*g^2) := by
  obtain ⟨m,V,_,hm,hm',hv,hdiv,_⟩ := rsl_half hc hL hde hd
  have hs := rso_central hc hL hv
  have hg := (cover_data hc).2.2.2.1
  have h0 := Nat.le_of_dvd (by positivity) hdiv
  have h1 : g*(4*m)<16*g^2 := by
    nlinarith only [Nat.mul_lt_mul_of_pos_left hm' hg]
  have h2 : 0< RSOMult C T := pow_pos (Nat.factorial_pos _) _
  exact lt_of_le_of_lt (rsi_absolute hs ha)
    (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h0 h1) h2)

theorem rso_direction {u v q g L d e C T : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v))
    (ha : RSIThreshold C T) :
    let k := orderOf (3:ZMod d)
    k=L ∨ (2*k=L ∧ L^(C+1)< RSOMult C T*(16*g^2)) ∨
      (3*k≤ L ∧ 3^(L-2*k)≤12*g^2) := by
  intro k
  rcases rsl_direction hc hL hde with hh|⟨hh,_⟩|⟨hk,ht,_⟩
  · exact .inl hh
  · refine .inr (.inl ⟨hh,?_⟩)
    rw [←hh]
    exact rso_half hc (hL.trans hh.symm) hde ((arc_order _ _).mp dvd_rfl) ha
  exact .inr (.inr ⟨hk,ht⟩)

theorem rso_growth {L s k g : ℕ} (hk : 3*k≤ L)
    (hL : (64*s+6)^2≤ L) (hg : g≤ L^s) : 12*g^2<3^(L-2*k) := by
  let a := Nat.sqrt L
  have ha : 64*s+6≤ a := Nat.le_sqrt.mpr (by rwa [←sq])
  have h2 : a*a≤ L := Nat.sqrt_le _
  have h3 : L≤ (a+1)^2 := (Nat.lt_succ_sqrt _).le.trans (by rw [sq])
  have h4 := Nat.mul_le_mul_right a (show 64*s≤ a by omega)
  rw [mul_assoc] at h4
  have h5 := hg.trans (Nat.pow_le_pow_left (h3.trans (rsx_growth (by omega))) s)
  have h6 : 4+a*s*2< L-2*k := by
    have h7 : 36≤ L := (Nat.pow_le_pow_left (show 6≤64*s+6 by omega) 2).trans hL
    rw [mul_comm a s]
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul (by decide : 12≤ (2:ℕ)^4)
    (Nat.pow_le_pow_left h5 2)) ?_
  rw [←pow_mul,←pow_mul,←pow_add,←mul_assoc a s 2]
  exact (Nat.pow_lt_pow_right (by decide : 1<2) h6).trans_le
    (Nat.pow_le_pow_left (by decide : 2≤3) _)

theorem rso_poly_one {u v q g L d e s T : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v))
    (ha : RSIThreshold (2*s) T) (h1 : (64*s+6)^2≤ L)
    (h2 : 16*RSOMult (2*s) T≤ L) (hg : g≤ L^s) :
    orderOf (3:ZMod d)=L := by
  rcases rso_direction hc hL hde ha with h|⟨_,hb⟩|⟨hk,ht⟩
  · exact h
  · exfalso
    apply (not_le.mpr hb)
    rw [←mul_assoc,mul_comm (RSOMult _ _),pow_succ' L (2*s),show L^(2*s)=(L^s)^2 by rw [mul_comm 2 s,pow_mul]]
    exact Nat.mul_le_mul h2 (Nat.pow_le_pow_left hg _)
  exact (not_le.mpr (rso_growth hk h1 hg) ht).elim

theorem rso_poly {u v q g L s T : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) (ha : RSIThreshold (2*s) T)
    (h1 : (64*s+6)^2≤ L) (h2 : 16*RSOMult (2*s) T≤ L) (hg : g≤ L^s) :
    orderOf (3:ZMod (v-u))=L ∧ orderOf (3:ZMod (v+u))=L := by
  obtain ⟨_,h,_,_,_⟩ := pair_bounds (cover_data hc)
  have he : v-u+u=v := by omega
  exact ⟨rso_poly_one (e:=v+u) hc hL (.inl ⟨he,rfl⟩) ha h1 h2 hg,
    rso_poly_one (e:=v-u) hc hL (.inr ⟨rfl,he⟩) ha h1 h2 hg⟩

def RSOSurvives (u v q g L : ℕ) : Prop :=
  (∀ C T B : ℕ, RSIThreshold C T → B ∣ q →
    (L/orderOf (3:ZMod B))^(C+1) ≤ RSOMult C T*(2*(q/B))) ∧
  (∀ h V C T : ℕ, L=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    RSIThreshold C T → ∀ B : ℕ, B ∣ RSFDen (2*(g^2*q)) V →
      (L/orderOf (3:ZMod B))^(C+1) ≤ RSOMult C T*(RSFDen (2*(g^2*q)) V/B)) ∧
  (∀ s T : ℕ, RSIThreshold (2*s) T → (64*s+6)^2≤ L →
    16*RSOMult (2*s) T≤ L → g≤ L^s →
    orderOf (3:ZMod (v-u))=L ∧ orderOf (3:ZMod (v+u))=L)

theorem rso_candidate {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) : RSOSurvives u v q g L := by
  refine ⟨fun _ _ _ => rso_relative hc hL,?_,fun _ _ => rso_poly hc hL⟩
  intro h V C T he hv ha B hb
  rw [he]
  exact rsi_relative (rso_central hc (hL.trans he) hv) ha hb

theorem rso_escape {u v q g L : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=L) (hbad : ¬RSOSurvives u v q g L) :
    ∃ i : ℕ, 2≤ i ∧ i+1< L ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2) := by
  have hf : ¬MirrorDigits L ((g*u)^2) := by
    intro hd
    have hc : CoverHit u v q g := by
      refine ⟨hs,?_⟩
      rw [hL]
      exact (mirror_root_digits hs hL.symm).mp hd
    exact hbad (rso_candidate hc hL)
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^L := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0< L := by
    by_contra! hn
    rw [show L=0 by omega,pow_zero] at hpow
    have hq : 0< q := by omega
    have : 0<2*q*g^2 := by positivity
    omega
  have hx : 2*(g*v)^2+1=2*(g*u)^2+3^L := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hx).1 2) hf

theorem rso_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g : ℕ, ¬(CoverHit u v q g ∧
      RSOSurvives u v q g (orderOf (3:ZMod q))) := by
  rw [exact_reduction]
  constructor
  · exact fun h u v q g hn => h u v q g (cover_data hn.1)
  intro h u v q g hv
  obtain ⟨hu,hc,he,hg,h1,h2,h3,h4⟩ := hv
  have hk : CoverHit u v q g := ⟨⟨hu,hc,he,hg,h1,h2,h3⟩,h4⟩
  exact h u v q g ⟨hk,rso_candidate hk rfl⟩

open Finset
open scoped Pointwise NNRat

section
variable {R : Type} [CommRing R] [DecidableEq R]

def SPImage (X : Finset R) (s : R) : Finset R := X.image (fun x => s*x)

def SPFit (X : Finset R) (s : R) (D : ℕ) : Prop :=
  (SPImage X s + X).card ≤ D*X.card

theorem spc_relax {X : Finset R} {s : R} {D E : ℕ} (h : SPFit X s D) (he : D≤ E) :
    SPFit X s E := le_trans h (Nat.mul_le_mul_right _ he)

theorem spc_cover {X : Finset R} {s : R} {D : ℕ} (hx : X.Nonempty)
    (h : SPFit X s D) :
    ∃ P : Finset R, P.card≤ D ∧ ∀ x∈X, ∃ y∈P, ∃ a∈X, ∃ b∈X, s*x=y+(a-b) := by
  have h1 : ((SPImage X s+X).card:ℝ)≤ D*(X.card:ℝ) := by exact_mod_cast
    (show (SPImage X s+X).card ≤ D*X.card from h)
  obtain ⟨P,_,hp,hu⟩ := Finset.ruzsa_covering_add hx h1
  refine ⟨P,by exact_mod_cast hp,?_⟩
  intro x hxx
  obtain ⟨y,hy,z,hz,he⟩ := mem_add.mp (hu (mem_image.mpr ⟨x,hxx,rfl⟩))
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  exact ⟨y,hy,a,ha,b,hb,he.symm⟩

theorem spc_plun {X : Finset R} {K : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ K*X.card) (m n : ℕ) :
    (m • X - n • X).card ≤ K^(m+n)*X.card := by
  have h1 := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hx X m n
  have hx0 := card_pos.mpr hx
  have h2 : ((X-X).card:ℚ≥0)/X.card≤ K := by
    exact (div_le_iff₀ (by positivity : (0:ℚ≥0)< X.card)).mpr (by exact_mod_cast hk)
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h2 (m+n)) (by positivity))
  exact_mod_cast h3

theorem spc_cost {X P : Finset R} {s : R} {D : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hp : P.card≤ D^3)
    (hu : ∀ x∈X, ∃ y∈P, ∃ a∈X, ∃ b∈X, ∃ c∈X, ∃ d∈X, s*x=y+(a+b-(c+d))) :
    SPFit X s (D^8) := by
  have hsub : SPImage X s + X ⊆ P + ((3:ℕ) • X - (2:ℕ) • X) := by
    intro z hz
    obtain ⟨w,hw,j,hj,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hxx,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,a,ha,b,hb,c,hc,d,hd,he⟩ := hu x hxx
    rw [he,show y+(a+b-(c+d))+j=y+(a+b+j-(c+d)) by ring]
    exact add_mem_add hy (sub_mem_sub
      (by rw [show 3=2+1 by decide,add_smul,one_smul,two_smul]
          exact add_mem_add (add_mem_add ha hb) hj)
      (by rw [two_smul];exact add_mem_add hc hd))
  have h1 := (card_le_card hsub).trans card_add_le
  have h2 := Nat.mul_le_mul hp (spc_plun hx hk 3 2)
  rw [←mul_assoc,←pow_add] at h2
  exact h1.trans h2

theorem spc_pair {X : Finset R} {s t : R} {D : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D) (hs : SPFit X s D) (ht : SPFit X t D) :
    SPFit X (s+t) (D^8) ∧ SPFit X (s-t) (D^8) ∧ SPFit X (s*t) (D^8) := by
  obtain ⟨P,hp,hp'⟩ := spc_cover hx hs
  obtain ⟨Q,hq,hq'⟩ := spc_cover hx ht
  have h1 : P.card*Q.card≤ D^3 := by
    have h2 := Nat.mul_le_mul hp hq
    rw [←sq] at h2
    exact h2.trans (Nat.pow_le_pow_right hD (by decide))
  refine ⟨spc_cost (P:=P+Q) hx hk (le_trans card_add_le h1) ?_,
    spc_cost (P:=P-Q) hx hk (le_trans card_sub_le h1) ?_,?_⟩
  · intro x hxx
    obtain ⟨p,hp,a,ha,b,hb,he⟩ := hp' x hxx
    obtain ⟨q,hq,c,hc,d,hd,hf⟩ := hq' x hxx
    refine ⟨_,add_mem_add hp hq,a,ha,c,hc,b,hb,d,hd,?_⟩
    rw [add_mul,he,hf]
    ring
  · intro x hxx
    obtain ⟨p,hp,a,ha,b,hb,he⟩ := hp' x hxx
    obtain ⟨q,hq,c,hc,d,hd,hf⟩ := hq' x hxx
    refine ⟨_,sub_mem_sub hp hq,a,ha,d,hd,b,hb,c,hc,?_⟩
    rw [sub_mul,he,hf]
    ring
  have h2 : (SPImage Q s + (P-P)).card≤ D^3 := by
    apply le_trans card_add_le
    have h3 : (SPImage Q s).card≤ D := le_trans card_image_le hq
    exact (Nat.mul_le_mul h3 (le_trans card_sub_le (Nat.mul_le_mul hp hp))).trans (by
      rw [←sq,pow_succ' D 2])
  apply spc_cost hx hk h2
  intro x hxx
  obtain ⟨q,hq,a,ha,b,hb,he⟩ := hq' x hxx
  obtain ⟨p,hp,c,hc,d,hd,hf⟩ := hp' a ha
  obtain ⟨p',hp',e,he',f,hf',hg⟩ := hp' b hb
  have hq'' : s*q∈SPImage Q s := mem_image.mpr ⟨q,hq,rfl⟩
  refine ⟨_,add_mem_add hq'' (sub_mem_sub hp hp'),c,hc,f,hf',d,hd,e,he',?_⟩
  rw [mul_assoc,he,mul_add,mul_sub,hf,hg]
  ring

theorem spc_inv {X : Finset R} {s v : R} {D : ℕ} (h : SPFit X s D)
    (hv : s*v=1) : SPFit X v D := by
  have hm : Set.MapsTo (fun x => s*x) ↑(SPImage X v + X) ↑(SPImage X s + X) := by
    intro x hx
    obtain ⟨w,hw,y,hy,rfl⟩ := mem_add.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    simp only [mem_coe,mul_add,←mul_assoc,hv,one_mul]
    rw [add_comm z]
    exact add_mem_add (mem_image.mpr ⟨y,hy,rfl⟩) hz
  have hi : Function.Injective (fun x : R => s*x) := by
    intro x y he
    have h1 : v*s=1 := (mul_comm _ _).trans hv
    have h2 := congrArg (fun z => v*z) he
    simpa only [←mul_assoc,h1,one_mul] using h2
  exact le_trans (card_le_card_of_injOn _ hm hi.injOn) h

def SPQuot (S : Finset R) (r : R) : Prop :=
  ∃ a∈S, ∃ b∈S, ∃ c∈S, ∃ d∈S, IsUnit (c-d) ∧ (c-d)*r=a-b

def SPDepth (D j : ℕ) : ℕ := D^(8^j)

theorem spc_depth {D : ℕ} (hD : 0< D) {i j : ℕ} (h : i≤ j) :
    SPDepth D i ≤ SPDepth D j := Nat.pow_le_pow_right hD (Nat.pow_le_pow_right (by decide) h)

theorem spc_base {D : ℕ} (hD : 0< D) (j : ℕ) : D≤ SPDepth D j := by
  simpa only [SPDepth,pow_zero,pow_one] using spc_depth hD (Nat.zero_le j)

theorem spc_next {X : Finset R} {s t : R} {D : ℕ} (j : ℕ) (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D)
    (hs : SPFit X s (SPDepth D j)) (ht : SPFit X t (SPDepth D j)) :
    SPFit X (s+t) (SPDepth D (j+1)) ∧ SPFit X (s-t) (SPDepth D (j+1)) ∧
    SPFit X (s*t) (SPDepth D (j+1)) := by
  have h1 := spc_base hD j
  rw [show SPDepth D (j+1)=(SPDepth D j)^8 by unfold SPDepth;rw [pow_succ 8,pow_mul]]
  exact spc_pair hx (hk.trans (Nat.mul_le_mul_right _ h1)) (lt_of_lt_of_le hD h1) hs ht

theorem spc_ratio {X S : Finset R} {D : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D)
    (hs : ∀ s∈S, SPFit X s D) {r : R} (hr : SPQuot S r) :
    SPFit X r (SPDepth D 2) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hcd,he⟩ := hr
  have h0 (s : R) (h : s∈S) := spc_relax (hs s h) (spc_base hD 0)
  have h1 := (spc_next 0 hx hk hD (h0 a ha) (h0 b hb)).2.1
  have h2 := (spc_next 0 hx hk hD (h0 c hc) (h0 d hd)).2.1
  obtain ⟨v,hv⟩ := hcd.exists_right_inv
  have h3 := (spc_next 1 hx hk hD h1 (spc_inv h2 hv)).2.2
  rwa [←he,mul_right_comm (c-d),hv,one_mul] at h3

theorem spc_expand {X S : Finset R} {D : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D)
    (hs : ∀ s∈S, SPFit X s D) {r : R} (hr : SPQuot S r)
    {s t : R} (h1 : s∈S) (h2 : t∈S) :
    SPFit X (s+(r+1)*t) (SPDepth D 5) := by
  have hrt := (spc_next 2 hx hk hD (spc_ratio hx hk hD hs hr)
    (spc_relax (hs _ h2) (spc_base hD 2))).2.2
  have hu := (spc_next 3 hx hk hD hrt (spc_relax (hs _ h2) (spc_base hD 3))).1
  rw [add_mul,one_mul]
  exact (spc_next 4 hx hk hD (spc_relax (hs _ h1) (spc_base hD 4)) hu).1

end

section
variable {m : ℕ} [NeZero m]
variable {X S T : Finset (ZMod m)}

theorem spc_gap (ht : 2≤ T.card) (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t))
    (hs : T ⊆ S) (hn : ¬∀ r, SPQuot S r) :
    ∃ r, SPQuot S r ∧ ¬SPQuot S (r+1) := by
  obtain ⟨s,hs',t,ht',hne⟩ := one_lt_card.mp ht
  have h0 : SPQuot S 0 :=
    ⟨s,hs hs',s,hs hs',s,hs hs',t,hs ht',hu _ hs' _ ht' hne,by simp⟩
  by_contra! hw
  apply hn
  have hi (n : ℕ) : SPQuot S (n:ZMod m) := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa using hw _ ih
  intro r
  simpa using hi r.val

omit [NeZero m] in
theorem spc_injective {r : ZMod m} (hr : ¬SPQuot S r)
    (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t)) (hs : T ⊆ S) :
    Set.InjOn (fun a : ZMod m × ZMod m => a.1 + r*a.2) ↑(S ×ˢ T) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  change a+r*b=c+r*d at he
  by_cases h : b=d
  · subst d
    exact Prod.ext (add_right_cancel he) rfl
  apply (hr ⟨c,hc,a,ha,b,hs hb,d,hs hd,hu _ hb _ hd h,?_⟩).elim
  linear_combination he

theorem spc_gain {D : ℕ} (hx : X.Nonempty) (hk : (X-X).card≤ D*X.card)
    (hD : 0< D) (ht : 2≤ T.card) (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t))
    (hs : T ⊆ S) (hg : ∀ s∈S, SPFit X s D) (hn : ¬∀ r, SPQuot S r) :
    ∃ U : Finset (ZMod m), T ⊆ U ∧ S.card*T.card≤ U.card ∧
      ∀ s∈U, SPFit X s (SPDepth D 5) := by
  obtain ⟨r,hr,hr'⟩ := spc_gap ht hu hs hn
  let f := fun a : ZMod m × ZMod m => a.1 + (r+1)*a.2
  let U := (S ×ˢ T).image f
  have hc : U.card=S.card*T.card := by
    unfold U f
    rw [card_image_of_injOn (spc_injective hr' hu hs),card_product]
  refine ⟨S ∪ U,hs.trans subset_union_left,hc ▸ card_le_card subset_union_right,?_⟩
  intro s h
  rcases mem_union.mp h with h|h
  · exact spc_relax (hg s h) (spc_base hD _)
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact spc_expand hx hk hD hg hr ha (hs hb)

theorem spc_iterate {D : ℕ} (hx : X.Nonempty) (hk : (X-X).card≤ D*X.card)
    (hD : 0< D) (ht : 2≤ T.card) (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t))
    (hs : T ⊆ S) (hg : ∀ s∈S, SPFit X s D) (l : ℕ) (hl : m< S.card*T.card^l) :
    ∀ r, SPFit X r (SPDepth D (5*l+2)) := by
  induction l generalizing S D with
  | zero =>
    exfalso
    have h := card_le_univ S
    rw [ZMod.card] at h
    rw [pow_zero,mul_one] at hl
    omega
  | succ l ih =>
    intro r
    by_cases h : ∀ r, SPQuot S r
    · exact spc_relax (spc_ratio hx hk hD hg (h r)) (spc_depth hD (by omega))
    obtain ⟨U,hU,hcard,hg'⟩ := spc_gain hx hk hD ht hu hs hg h
    have h1 := spc_base hD 5
    have h2 : m< U.card*T.card^l := by
      rw [pow_succ',←mul_assoc] at hl
      exact hl.trans_le (Nat.mul_le_mul_right _ hcard)
    have hi := ih (hk.trans (Nat.mul_le_mul_right _ h1)) (lt_of_lt_of_le hD h1) hU hg' h2 r
    rw [show 5*(l+1)+2=5+(5*l+2) by omega]
    unfold SPDepth at *
    rw [pow_add,pow_mul]
    exact hi

end

section
variable {R : Type} [CommRing R] [DecidableEq R]

theorem spc_scale (X : Finset R) (s : R) :
    (SPImage X s - SPImage X s).card≤ (X-X).card := by
  have hsub : SPImage X s - SPImage X s ⊆ SPImage (X-X) s := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x-y,sub_mem_sub hx hy,mul_sub s x y⟩
  exact le_trans (card_le_card hsub) card_image_le

theorem spc_inter {X : Finset R} {s : R} {D K : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ K*X.card) (h : X.card≤ D*(X ∩ SPImage X s).card) :
    SPFit X (-s) (D*K^2) := by
  let Y := X ∩ SPImage X s
  have h1 := ruzsa_triangle_inequality_sub_sub_sub X Y (SPImage X s)
  have ha : X-Y ⊆ X-X := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    exact sub_mem_sub ha (mem_inter.mp hb).1
  have hb : SPImage X s-Y ⊆ SPImage X s-SPImage X s := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    exact sub_mem_sub ha (mem_inter.mp hb).2
  have h2 : SPImage X (-s)+X ⊆ X-SPImage X s := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [neg_mul,add_comm,←sub_eq_add_neg]
    exact sub_mem_sub hb (mem_image.mpr ⟨x,hx,rfl⟩)
  apply le_trans (card_le_card h2)
  apply le_of_mul_le_mul_right _ (card_pos.mpr hx)
  calc
    _ ≤ (X-SPImage X s).card*(D*Y.card) := Nat.mul_le_mul_left _ h
    _ = D*((X-SPImage X s).card*Y.card) := by ring
    _ ≤ D*((K*X.card)*(K*X.card)) := Nat.mul_le_mul_left _ (h1.trans
      (Nat.mul_le_mul ((card_le_card ha).trans hk)
        ((card_le_card hb).trans ((spc_scale X s).trans hk))))
    _ = _ := by ring

end

open Finset
open scoped Pointwise

theorem spk_lower {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) (hm : ∀ x∈S, f x∈T) :
    S.card^2 ≤ T.card*(∑ x∈S, ∑ y∈S, if f x=f y then 1 else 0) := by
  have h1 := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ))
    (fun b => (S.filter fun x => f x=b).card)
  have h2 : (∑ x∈S, ∑ y∈S, if f x=f y then (1:ℕ) else 0) =
      ∑ b∈T, (S.filter fun x => f x=b).card^2 := by
    rw [←sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro b _
    let U := S.filter fun x => f x=b
    have h3 (x : α) (hx : x∈U) :
        (∑ y∈S, if f x=f y then (1:ℕ) else 0)=U.card := by
      rw [(mem_filter.mp hx).2]
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      have h4 : (S.filter (fun y => b=f y))=U := by ext; simp [U,eq_comm]
      rw [h4]
    rw [sum_congr rfl h3,sum_const,smul_eq_mul]
    exact (sq _).symm
  have he : ∑ b∈T,(S.filter fun x => f x=b).card=S.card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ)))
  rw [h2]
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,he] using h1

section
variable {m : ℕ} [NeZero m]

def SPBad (X : Finset (ZMod m)) : ℕ :=
  ∑ x∈X, ∑ y∈X, if IsUnit (x-y) then 0 else 1

theorem spk_unit (x y u v : ZMod m) (hu : IsUnit (x-y)) :
    (∑ r : ZMod m, if r*x+u=r*y+v then (1:ℕ) else 0) ≤ 1 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_one_iff.mpr
  intro r s hr hs
  have h1 := (mem_filter.mp hr).2
  have h2 := (mem_filter.mp hs).2
  apply hu.mul_left_inj.mp
  linear_combination h1-h2

omit [NeZero m] in
theorem spk_single (X : Finset (ZMod m)) (x y u r : ZMod m) :
    (∑ v∈X, if r*x+u=r*y+v then (1:ℕ) else 0) ≤ 1 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_one_iff.mpr
  intro v w hv hw
  exact add_left_cancel (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)

theorem spk_one (X : Finset (ZMod m)) (x y u : ZMod m) :
    (∑ r : ZMod m, ∑ v∈X, if r*x+u=r*y+v then (1:ℕ) else 0) ≤
      X.card + m*(if IsUnit (x-y) then 0 else 1) := by
  by_cases h : IsUnit (x-y)
  · rw [if_pos h,mul_zero,add_zero,sum_comm]
    simpa using sum_le_sum (s:=X) (fun v _ => spk_unit x y u v h)
  rw [if_neg h,mul_one]
  have h1 := sum_le_sum (s:=(univ:Finset (ZMod m))) (fun r _ => spk_single X x y u r)
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,ZMod.card] at h1
  exact h1.trans (Nat.le_add_left _ _)

def SPCount (X : Finset (ZMod m)) (r : ZMod m) : ℕ :=
  ∑ x∈X, ∑ y∈X, ∑ u∈X, ∑ v∈X, if r*x+u=r*y+v then 1 else 0

omit [NeZero m] in
theorem spk_point {X : Finset (ZMod m)} {r : ZMod m} {D : ℕ} (h : SPFit X r D) :
    X.card^4 ≤ D*X.card*SPCount X r := by
  have h1 := spk_lower (X ×ˢ X) (fun t => r*t.1+t.2) (SPImage X r+X)
    (fun t ht => add_mem_add (mem_image.mpr ⟨t.1,(mem_product.mp ht).1,rfl⟩)
      (mem_product.mp ht).2)
  simp only [sum_product,card_product] at h1
  rw [show X.card^4 = (X.card*X.card)^2 by ring]
  refine h1.trans (Nat.mul_le_mul h (le_of_eq ?_))
  unfold SPCount
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem spk_average (X : Finset (ZMod m)) :
    ∑ r : ZMod m, SPCount X r ≤ X.card^4 + m*X.card*SPBad X := by
  unfold SPCount
  rw [sum_comm]
  have h1 (x y : ZMod m) :
      (∑ r : ZMod m, ∑ u∈X, ∑ v∈X, if r*x+u=r*y+v then (1:ℕ) else 0) ≤
      X.card^2 + m*X.card*(if IsUnit (x-y) then 0 else 1) := by
    rw [sum_comm]
    refine (sum_le_sum (fun u _ => spk_one X x y u)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ x∈X, ∑ y∈X, (X.card^2 + m*X.card*(if IsUnit (x-y) then 0 else 1)) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum (fun y _ => h1 x y)
    _ = _ := by
      unfold SPBad
      simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum]
      ring

theorem spk_bound {X : Finset (ZMod m)} {D : ℕ} (hx : X.Nonempty)
    (h : ∀ r, SPFit X r D) :
    m*X.card^2 ≤ D*X.card*X.card^2 + D*m*SPBad X := by
  have hx0 := card_pos.mpr hx
  have h1 := sum_le_sum (s:=(univ : Finset (ZMod m))) (fun r _ => spk_point (h r))
  rw [sum_const,smul_eq_mul,card_univ,ZMod.card,←mul_sum] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (spk_average X))
  apply le_of_mul_le_mul_right _ (by positivity : 0< X.card^2)
  convert h2 using 1 <;> ring

theorem spk_escape {X : Finset (ZMod m)} {D : ℕ} (hx : X.Nonempty)
    (h1 : 2*D*X.card< m) (h2 : 2*D*SPBad X≤ X.card^2) :
    ∃ r, ¬SPFit X r D := by
  by_contra! hn
  have hx0 := card_pos.mpr hx
  have h3 := Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0< X.card^2)
  have h4 := Nat.mul_le_mul_left m h2
  have h5 := spk_bound hx hn
  linarith only [h3,h4,h5]

theorem spk_no_family {X T : Finset (ZMod m)} {D l : ℕ} (hx : X.Nonempty)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D)
    (ht : 2≤ T.card) (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t))
    (hg : ∀ s∈T, SPFit X s D) (hl : m< T.card^(l+1))
    (h1 : 2*SPDepth D (5*l+2)*X.card< m)
    (h2 : 2*SPDepth D (5*l+2)*SPBad X≤ X.card^2) : False := by
  obtain ⟨r,hr⟩ := spk_escape hx h1 h2
  apply hr
  exact spc_iterate hx hk hD ht hu (Subset.refl T) hg l (by rwa [pow_succ'] at hl) r

theorem spk_monotone {X B : Finset (ZMod m)} (h : X ⊆ B) : SPBad X ≤ SPBad B := by
  unfold SPBad
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum (fun _ _ => sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))

theorem spk_subfamily {X B T : Finset (ZMod m)} {D l K : ℕ} (hx : X.Nonempty)
    (hs : X ⊆ B) (hK : 0< K) (hb : B.card≤ K*X.card)
    (hk : (X-X).card≤ D*X.card) (hD : 0< D)
    (ht : 2≤ T.card) (hu : ∀ s∈T, ∀ t∈T, s≠t → IsUnit (s-t))
    (hg : ∀ s∈T, SPFit X s D) (hl : m< T.card^(l+1))
    (h1 : 2*SPDepth D (5*l+2)*B.card< m)
    (h2 : 2*SPDepth D (5*l+2)*K^2*SPBad B≤ B.card^2) : False := by
  apply spk_no_family hx hk hD ht hu hg hl (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (card_le_card hs)) h1)
  apply le_of_mul_le_mul_left _ (by positivity : 0< K^2)
  have h3 := h2.trans (Nat.pow_le_pow_left hb 2)
  rw [mul_pow] at h3
  rw [show K^2*(2*SPDepth D (5*l+2)*SPBad X)=
    2*SPDepth D (5*l+2)*K^2*SPBad X by ring]
  exact le_trans (Nat.mul_le_mul_left _ (spk_monotone hs)) h3

end

open Finset
open scoped Pointwise

section
variable {ι : Type} [DecidableEq ι]

def SPCol (B : Finset ι) (R : ι → Finset ι) (z : ι) : Finset ι :=
  B.filter (fun x => z∈R x)

def SPThin (B : Finset ι) (R : ι → Finset ι) (K : ℕ) (x y : ι) : Bool :=
  decide (K*(R x ∩ R y).card < B.card)

def SPLoss (B : Finset ι) (R : ι → Finset ι) (K : ℕ) (U : Finset ι) : ℕ :=
  ∑ x∈U, ∑ y∈U, if SPThin B R K x y then 1 else 0

theorem spg_edges (B : Finset ι) (R : ι → Finset ι) (hr : ∀ x∈B, R x⊆B) :
    ∑ z∈B, (SPCol B R z).card = ∑ x∈B, (R x).card := by
  have h1 (z : ι) : (SPCol B R z).card = ∑ x∈B, if z∈R x then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr (hr x hx)]

theorem spg_single (B : Finset ι) (R : ι → Finset ι) (K : ℕ) (x y : ι) :
    K*(∑ z∈B, if z∈R x then (if z∈R y then
      (if SPThin B R K x y then 1 else 0) else 0) else 0) ≤ B.card := by
  by_cases h : K*(R x ∩ R y).card < B.card
  · have he (z : ι) :
        (if z∈R x then (if z∈R y then
        (if SPThin B R K x y then (1:ℕ) else 0) else 0) else 0) =
        (if z∈R x ∩ R y then 1 else 0) := by
      by_cases hx : z∈R x <;> simp [SPThin,h,hx]
    simp_rw [he]
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter]
    exact (Nat.mul_le_mul_left K (card_le_card inter_subset_right)).trans h.le
  simp [SPThin,h]

theorem spg_loss (B : Finset ι) (R : ι → Finset ι) (K : ℕ) :
    K*(∑ z∈B, SPLoss B R K (SPCol B R z)) ≤ B.card^3 := by
  simp only [SPLoss,SPCol,sum_filter]
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _x∈B, ∑ _y∈B, B.card := by
      apply sum_le_sum
      intro x _
      simp only [ite_sum_zero]
      rw [sum_comm,mul_sum]
      exact sum_le_sum (fun y _ => spg_single B R K x y)
    _ = _ := by rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul];ring

theorem spg_choose {B : Finset ι} (R : ι → Finset ι) {D : ℕ}
    (hb : B.Nonempty) (hr : ∀ x∈B, R x⊆B)
    (hd : B.card^2≤ D*∑ x∈B, (R x).card) :
    ∃ U ⊆ B, B.card≤2*D*U.card ∧ 16*SPLoss B R (64*D^2) U< U.card^2 := by
  have hb0 := card_pos.mpr hb
  let u := fun z => (SPCol B R z).card
  let w := fun z => SPLoss B R (64*D^2) (SPCol B R z)
  have h1 : (∑ z∈B,u z)^2 ≤ B.card*∑ z∈B,(u z)^2 := by
    simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
      (sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ)) u)
  rw [←spg_edges B R hr] at hd
  have h2 : B.card^3≤ D^2*∑ z∈B,(u z)^2 := by
    apply le_of_mul_le_mul_left _ hb0
    calc
      _ = (B.card^2)^2 := by ring
      _ ≤ (D*∑ z∈B,u z)^2 := Nat.pow_le_pow_left hd _
      _ ≤ D^2*(B.card*∑ z∈B,u z^2) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h3 : 64*D^2*(∑ z∈B,w z)≤ B.card^3 := spg_loss B R _
  have hx : ∃ z∈B, B.card^2+32*D^2*w z < 2*D^2*(u z)^2 := by
    by_contra! hn
    have h4 := sum_le_sum hn
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h4
    have h5 : 0< B.card^3 := by positivity
    linarith only [h2,h3,h4,h5]
  obtain ⟨z,_,hz⟩ := hx
  have hD : 0< D := by
    by_contra! hn
    rw [show D=0 by omega] at hz
    simp at hz
  refine ⟨SPCol B R z,filter_subset _ _,?_,?_⟩
  · change B.card≤2*D*u z
    by_contra! hn
    have h4 := Nat.pow_lt_pow_left hn (by decide : 2≠0)
    linarith only [hz,h4,show 0≤D^2*(u z)^2 by positivity,show 0≤32*D^2*w z by omega]
  · change 16*w z< u z^2
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤2*D^2)
    linarith only [hz,show 0≤ B.card^2 by omega]

theorem spg_good {B U : Finset ι} (R : ι → Finset ι) {K : ℕ}
    (hl : 16*SPLoss B R K U< U.card^2) :
    ∃ X ⊆ U, U.card≤2*X.card ∧ ∀ x∈X, ∀ y∈X,
      ∃ Z : Finset ι, U.card≤2*Z.card ∧ ∀ z∈Z,
        B.card≤ K*(R x ∩ R z).card ∧ B.card≤ K*(R y ∩ R z).card := by
  let bad := fun x => U.filter (fun y => SPThin B R K x y)
  let X := U.filter (fun x => 4*(bad x).card≤ U.card)
  have hs : X ⊆ U := filter_subset _ _
  have he : SPLoss B R K U = ∑ x∈U,(bad x).card := by
    apply sum_congr rfl
    intro x _
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have hb : (U \ X).card*U.card ≤ 4*SPLoss B R K U := by
    rw [he,mul_sum,←smul_eq_mul,←sum_const]
    refine (sum_le_sum (s:=U \ X) (g:=fun x => 4*(bad x).card) ?_).trans
      (sum_le_sum_of_subset (sdiff_subset))
    intro x hx
    obtain ⟨hxU,hxX⟩ := mem_sdiff.mp hx
    exact (lt_of_not_ge (fun ht => hxX (mem_filter.mpr ⟨hxU,ht⟩))).le
  have hu : 0< U.card := Nat.pos_of_ne_zero (fun h => by simp [h] at hl)
  have hc : 2*(U \ X).card < U.card := by
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [hl,hb,show 0≤ SPLoss B R K U by omega]
  refine ⟨X,hs,by have := card_sdiff_add_card_eq_card hs; omega,?_⟩
  intro x hx y hy
  have h1 : 4*(bad x).card≤ U.card := (mem_filter.mp hx).2
  have h2 : 4*(bad y).card≤ U.card := (mem_filter.mp hy).2
  refine ⟨U \ (bad x ∪ bad y),?_,?_⟩
  · have := card_union_le (bad x) (bad y)
    have := le_card_sdiff (bad x ∪ bad y) U
    omega
  intro z hz
  obtain ⟨hzU,hn⟩ := mem_sdiff.mp hz
  simp [bad,hzU,SPThin] at hn
  exact hn

end

section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def SPRow (B P : Finset G) (x : G) := B.filter (fun z => x-z∈P)

def SPQuad (P : Finset G) := P ×ˢ P ×ˢ P ×ˢ P

def SPAlt (v : G × G × G × G) : G := v.1-v.2.1+v.2.2.1-v.2.2.2

theorem spg_paths (B P Z : Finset G) (x y : G) :
    (∑ z∈Z, (SPRow B P x ∩ SPRow B P z).card*(SPRow B P y ∩ SPRow B P z).card) ≤
      ((SPQuad P).filter (fun v => SPAlt v=x-y)).card := by
  let R := SPRow B P
  let A : Finset (Σ _ : G, G × G) := Z.sigma (fun z => (R x ∩ R z) ×ˢ (R y ∩ R z))
  let f : (Σ _ : G, G × G) → G × G × G × G := fun ⟨z,a,b⟩ => (x-a,z-a,z-b,y-b)
  have h : A.card ≤ ((SPQuad P).filter (fun v => SPAlt v=x-y)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨z,a,b⟩ hv
      obtain ⟨⟨hxa,hza⟩,hyb,hzb⟩ := (show (a∈R x ∧ a∈R z) ∧ b∈R y ∧ b∈R z by
        simpa only [A,mem_coe,mem_sigma,mem_product,mem_inter] using (mem_sigma.mp hv).2)
      refine mem_filter.mpr ⟨?_,?_⟩
      · exact mem_product.mpr ⟨(mem_filter.mp hxa).2,mem_product.mpr
          ⟨(mem_filter.mp hza).2,mem_product.mpr ⟨(mem_filter.mp hzb).2,(mem_filter.mp hyb).2⟩⟩⟩
      change x-a-(z-a)+(z-b)-(y-b)=x-y
      abel
    · rintro ⟨z,a,b⟩ _ ⟨w,c,d⟩ _ he
      change (x-a,z-a,z-b,y-b)=(x-c,w-c,w-d,y-d) at he
      simp only [Prod.mk.injEq] at he
      have ha : a=c := by simpa using he.1
      subst c
      have hz : z=w := by simpa using he.2.1
      have hb : b=d := by simpa using he.2.2.2
      subst w
      subst d
      rfl
  simpa only [A,card_sigma,card_product,R] using h

theorem spg_fibers {B P Z : Finset G} {D K : ℕ} {x y : G}
    (hz : B.card≤4*D*Z.card) (hg : ∀ z∈Z,
      B.card≤ K*(SPRow B P x ∩ SPRow B P z).card ∧
      B.card≤ K*(SPRow B P y ∩ SPRow B P z).card) :
    B.card^3≤4*D*K^2*((SPQuad P).filter (fun v => SPAlt v=x-y)).card := by
  calc
    _ = B.card*B.card^2 := by ring
    _ ≤ 4*D*Z.card*B.card^2 := Nat.mul_le_mul_right _ hz
    _ = 4*D*∑ _z∈Z,B.card^2 := by rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ 4*D*(K^2*(∑ z∈Z,
        (SPRow B P x ∩ SPRow B P z).card*(SPRow B P y ∩ SPRow B P z).card)) := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      apply sum_le_sum
      intro z h
      rw [sq,sq,mul_mul_mul_comm K]
      exact Nat.mul_le_mul (hg z h).1 (hg z h).2
    _ ≤ _ := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_left _ (spg_paths B P Z x y)

theorem spg_cover {B P : Finset G} {D : ℕ} (hb : B.Nonempty)
    (hd : B.card^2≤ D*∑ x∈B,(SPRow B P x).card) :
    ∃ X ⊆ B, B.card≤4*D*X.card ∧
      (X-X).card*B.card^3 ≤ 4*D*(64*D^2)^2*P.card^4 := by
  obtain ⟨U,hu,hn,hl⟩ := spg_choose (SPRow B P) hb (fun _ _ => filter_subset _ _) hd
  obtain ⟨X,hx,hs,hg⟩ := spg_good (SPRow B P) hl
  refine ⟨X,hx.trans hu,?_,?_⟩
  · calc
      _ ≤ 2*D*(2*X.card) := hn.trans (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring
  have hf (d : G) (hdx : d∈X-X) : B.card^3 ≤
      4*D*(64*D^2)^2*((SPQuad P).filter (fun v => SPAlt v=d)).card := by
    obtain ⟨x,hxx,y,hyy,rfl⟩ := mem_sub.mp hdx
    obtain ⟨Z,hz,hp⟩ := hg x hxx y hyy
    exact spg_fibers (Z:=Z) (by
      calc
        _ ≤ 2*D*(2*Z.card) := hn.trans (Nat.mul_le_mul_left _ hz)
        _ = _ := by ring) hp
  have h := sum_le_sum hf
  rw [sum_const,smul_eq_mul,←mul_sum,sum_card_fiberwise_eq_card_filter] at h
  refine h.trans (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans ?_))
  simp only [SPQuad,card_product]
  exact le_of_eq (by ring)

theorem spg_extract {B P : Finset G} {D H : ℕ} (hb : B.Nonempty)
    (hd : B.card^2≤ D*∑ x∈B,(SPRow B P x).card) (hp : P.card≤ H*B.card) :
    ∃ X ⊆ B, X.Nonempty ∧ B.card≤4*D*X.card ∧
      (X-X).card ≤ 65536*D^6*H^4*X.card := by
  obtain ⟨X,hs,hx,hc⟩ := spg_cover hb hd
  have hn := card_pos.mpr hb
  refine ⟨X,hs,?_,hx,?_⟩
  · rw [←card_pos]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hx
    omega
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  calc
    _ ≤ 4*D*(64*D^2)^2*(H*B.card)^4 :=
      hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    _ = (4*D*(64*D^2)^2*H^4*B.card^3)*B.card := by ring
    _ ≤ (4*D*(64*D^2)^2*H^4*B.card^3)*(4*D*X.card) := Nat.mul_le_mul_left _ hx
    _ = _ := by ring

end

open Finset
open scoped Pointwise

section
variable {ι : Type} [DecidableEq ι]

theorem spm_overlap {I : Finset ℕ} {P : Finset ι} {n : ℕ} (A : ℕ → Finset ι)
    (hs : ∀ i∈I,A i⊆P) (hn : ∀ i∈I,(A i).card=n) :
    (I.card*n)^2 ≤ P.card*∑ i∈I, ∑ j∈I,(A i ∩ A j).card := by
  let f : ℕ → ι → ℕ := fun i z => if z∈A i then 1 else 0
  let w : ι → ℕ := fun z => ∑ i∈I, f i z
  have he : ∑ z∈P,w z = I.card*n := by
    unfold w f
    rw [sum_comm]
    apply sum_const_nat
    intro i hi
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,
      inter_eq_right.mpr (hs i hi),hn i hi]
  have hq : ∑ z∈P,(w z)^2 = ∑ i∈I, ∑ j∈I,(A i ∩ A j).card := by
    unfold w
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i hi => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    have h1 (z : ι) : f i z * f j z = if z∈A i ∩ A j then 1 else 0 := by
      by_cases h : z∈A i <;> simp [f,h]
    simp_rw [h1]
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,
      inter_eq_right.mpr (inter_subset_left.trans (hs i hi))]
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,he,hq] using
    (sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) w)

theorem spm_heavy {I : Finset ℕ} {n K : ℕ} (w : ℕ → ℕ)
    (hn : 0< n) (hw : ∀ j∈I,w j≤ n) (hs : I.card*n ≤ K*∑ j∈I,w j) :
    I.card ≤ 2*K*(I.filter (fun j => n≤2*K*w j)).card := by
  let J := I.filter (fun j => n≤2*K*w j)
  have h : 2*K*∑ j∈I,w j ≤ I.card*n + J.card*(2*K*n) := by
    rw [mul_sum]
    have h1 (j : ℕ) (hj : j∈I) :
        2*K*w j ≤ n+(if n≤2*K*w j then 2*K*n else 0) := by
      split
      · exact le_add_left (Nat.mul_le_mul_left _ (hw j hj))
      · omega
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_right _ hn
  change I.card*n ≤ 2*K*J.card*n
  linarith only [h,hs]

theorem spm_row {I : Finset ℕ} {P : Finset ι} {n K : ℕ} (A : ℕ → Finset ι)
    (hi : I.Nonempty) (hs : ∀ i∈I,A i⊆P) (hn : ∀ i∈I,(A i).card=n)
    (hn0 : 0< n) (hp : P.card≤ K*n) :
    ∃ i∈I, ∃ J ⊆ I, I.card≤2*K*J.card ∧
      ∀ j∈J,n≤2*K*(A i ∩ A j).card := by
  have h : I.card*(I.card*n) ≤ ∑ i∈I,K*∑ j∈I,(A i ∩ A j).card := by
    rw [←mul_sum]
    apply le_of_mul_le_mul_left _ hn0
    have h1 := (spm_overlap A hs hn).trans (Nat.mul_le_mul_right _ hp)
    rw [show n*(I.card*(I.card*n))=(I.card*n)^2 by ring,←mul_assoc,mul_comm n K]
    exact h1
  have h2 : ∃ i∈I, I.card*n≤ K*∑ j∈I,(A i ∩ A j).card := by
    by_contra! ha
    have hb := sum_lt_sum_of_nonempty hi ha
    rw [sum_const,smul_eq_mul] at hb
    exact hb.not_ge h
  obtain ⟨i,hi0,hc⟩ := h2
  refine ⟨i,hi0,I.filter (fun j => n≤2*K*(A i ∩ A j).card),filter_subset _ _,
    spm_heavy (fun j => (A i ∩ A j).card) hn0 ?_ hc,fun _ hj => (mem_filter.mp hj).2⟩
  intro j _
  exact (card_le_card inter_subset_left).trans (hn i hi0).le

end

section
variable {R : Type} [CommRing R] [DecidableEq R]

theorem spm_scale (X : Finset R) {s : R} (hs : IsUnit s) :
    (SPImage X s).card = X.card := by
  exact card_image_of_injOn (fun _ _ _ _ h => hs.mul_right_inj.mp h)

theorem spm_normalize (X : Finset R) {s v : R} (t : R) (hu : IsUnit v) (hv : v*s=1) :
    (SPImage X s ∩ SPImage X t).card ≤ (X ∩ SPImage X (v*t)).card := by
  apply card_le_card_of_injOn (fun z => v*z)
  · intro z hz
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    apply mem_inter.mpr
    constructor
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz1
      simpa only [←mul_assoc,hv,one_mul] using hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz2
      exact mem_image.mpr ⟨y,hy,mul_assoc _ _ _⟩
  · exact fun _ _ _ _ h => hu.mul_right_inj.mp h

theorem spm_many [Nontrivial R] {I : Finset ℕ} {P X : Finset R} {K D : ℕ}
    (s : ℕ → R) (hi : I.Nonempty) (hx : X.Nonempty)
    (hu : ∀ i∈I,IsUnit (s i)) (hd : ∀ i∈I, ∀ j∈I,i≠j → IsUnit (s i-s j))
    (hs : ∀ i∈I,SPImage X (s i)⊆P) (hp : P.card≤ K*X.card)
    (hk : (X-X).card≤ D*X.card) :
    ∃ T : Finset R, I.card≤2*K*T.card ∧
      (∀ a∈T,∀ b∈T,a≠b → IsUnit (a-b)) ∧ ∀ a∈T, SPFit X a (2*K*D^2) := by
  obtain ⟨i,hi0,J,hj,hc,hg⟩ := spm_row (fun i => SPImage X (s i)) hi hs
    (fun i h => spm_scale X (hu i h)) (card_pos.mpr hx) hp
  obtain ⟨a,ha⟩ := hu i hi0
  let v : R := ↑a⁻¹
  have hv : v*s i=1 := by rw [←ha];exact a.inv_val
  have hv0 : IsUnit v := (a⁻¹).isUnit
  let f := fun j => -(v*s j)
  have hf (j : ℕ) (hj0 : j∈J) (r : ℕ) (hr : r∈J) (hne : j≠r) :
      IsUnit (f j-f r) := by
    rw [show f j-f r=v*(s r-s j) by unfold f;ring]
    exact hv0.mul (hd r (hj hr) j (hj hj0) (Ne.symm hne))
  have hf0 : Set.InjOn f ↑J := by
    intro j h1 r h2 e
    by_contra hne
    exact (hf j h1 r h2 hne).ne_zero (sub_eq_zero.mpr e)
  refine ⟨J.image f,by rw [card_image_of_injOn hf0];exact hc,?_,?_⟩
  · intro b hb c hcc he
    obtain ⟨j,hj0,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hcc
    exact hf j hj0 r hr (fun h => he (congrArg f h))
  intro b hb
  obtain ⟨j,hj0,rfl⟩ := mem_image.mp hb
  exact spc_inter hx hk ((hg j hj0).trans (Nat.mul_le_mul_left _
    (spm_normalize X (s j) hv0 hv)))

end

section
variable {m : ℕ} [NeZero m]

theorem spm_red {p : ℕ} (hp : p∣m) (x : ZMod m) :
    ZMod.castHom hp (ZMod p) x=(x.val:ZMod p) := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

theorem spm_prime {x y : ZMod m} (h : ¬IsUnit (x-y)) :
    ∃ p∈m.primeFactors,(x.val:ZMod p)=(y.val:ZMod p) := by
  have h1 : ¬(x-y).val.Coprime m := by
    intro hc
    exact h (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime _ _).mpr hc)
  obtain ⟨p,hp,hd,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h1
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hm,NeZero.ne _⟩,?_⟩
  rw [←spm_red hm,←spm_red hm,←sub_eq_zero,←map_sub,spm_red,ZMod.natCast_eq_zero_iff]
  exact hd

theorem spm_separate {u : ℕ} {H i j : ℕ}
    (ho : ∀ p∈m.primeFactors, H≤ orderOf (u : ZMod p)) (hi : i< H) (hj : j< H) (hd : i≠j) :
    IsUnit ((u:ZMod m)^i-(u:ZMod m)^j) := by
  by_contra hn
  obtain ⟨p,hp,he⟩ := spm_prime hn
  have hm := (Nat.mem_primeFactors.mp hp).2.1
  rw [←spm_red hm,←spm_red hm,map_pow,map_pow,map_natCast] at he
  exact hd (pow_injOn_Iio_orderOf (hi.trans_le (ho p hp)) (hj.trans_le (ho p hp)) he)

theorem spm_fiber {B P : Finset (ZMod m)} {x : ZMod m} {H u p : ℕ}
    (hu : IsUnit (u:ZMod m)) (hx : IsUnit x) (hp : p∣m)
    (ho : H≤ orderOf (u : ZMod p)) (hs : ∀ i< H,SPImage B ((u:ZMod m)^i)⊆P) :
    H*(B.filter (fun y => (x.val:ZMod p)=(y.val:ZMod p))).card ≤ P.card := by
  let Y := B.filter (fun y => (x.val:ZMod p)=(y.val:ZMod p))
  let f : ℕ × ZMod m → ZMod m := fun v => (u:ZMod m)^v.1*v.2
  change H*Y.card ≤ P.card
  rw [←card_range H,←card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,y⟩ h
    obtain ⟨hi,hy⟩ := mem_product.mp h
    exact hs i (mem_range.mp hi) (mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩)
  rintro ⟨i,y⟩ hiy ⟨j,z⟩ hjz e
  obtain ⟨hi,hy⟩ := mem_product.mp hiy
  obtain ⟨hj,hz⟩ := mem_product.mp hjz
  change (u:ZMod m)^i*y = (u:ZMod m)^j*z at e
  let π := ZMod.castHom hp (ZMod p)
  have hy0 : π x=π y := by rw [spm_red,spm_red];exact (mem_filter.mp hy).2
  have hz0 : π x=π z := by rw [spm_red,spm_red];exact (mem_filter.mp hz).2
  have h1 := congrArg π e
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,←hy0,←hz0] at h1
  have he := (hx.map π).mul_left_inj.mp h1
  have hij : i=j := pow_injOn_Iio_orderOf ((mem_range.mp hi).trans_le ho)
    ((mem_range.mp hj).trans_le ho) he
  subst j
  exact Prod.ext rfl ((hu.pow i).mul_right_inj.mp e)

theorem spm_badrow {B P : Finset (ZMod m)} {x : ZMod m} {H u : ℕ}
    (hu : IsUnit (u:ZMod m)) (hx : IsUnit x)
    (ho : ∀ p∈m.primeFactors,H≤ orderOf (u:ZMod p)) (hs : ∀ i< H,SPImage B ((u:ZMod m)^i)⊆P) :
    H*(∑ y∈B, if IsUnit (x-y) then 0 else 1) ≤ m.primeFactors.card*P.card := by
  let A := fun p => B.filter (fun y => (x.val:ZMod p)=(y.val:ZMod p))
  have h1 : B.filter (fun y => ¬IsUnit (x-y)) ⊆ m.primeFactors.biUnion A := by
    intro y hy
    obtain ⟨hb,hn⟩ := mem_filter.mp hy
    obtain ⟨p,hp,he⟩ := spm_prime hn
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hb,he⟩⟩
  have h2 (y : ZMod m) : (if IsUnit (x-y) then (0:ℕ) else 1) =
      (if ¬IsUnit (x-y) then 1 else 0) := by simp
  simp_rw [h2]
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card h1).trans card_biUnion_le))
  rw [mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun p h => spm_fiber hu hx (Nat.mem_primeFactors.mp h).2.1 (ho p h) hs)

theorem spm_bad {B P : Finset (ZMod m)} {H u : ℕ}
    (hu : IsUnit (u:ZMod m)) (hb : ∀ x∈B,IsUnit x)
    (ho : ∀ p∈m.primeFactors,H≤ orderOf (u:ZMod p)) (hs : ∀ i< H,SPImage B ((u:ZMod m)^i)⊆P) :
    H*SPBad B ≤ m.primeFactors.card*P.card*B.card := by
  unfold SPBad
  rw [mul_sum,mul_comm _ B.card,←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun x h => spm_badrow hu (hb x h) ho hs)

theorem spm_obstruction {X B P : Finset (ZMod m)} {u H Y K D E l : ℕ}
    (hm : 1< m) (hu : IsUnit (u:ZMod m)) (hb : ∀ x∈B,IsUnit x)
    (ho : ∀ p∈m.primeFactors,H≤ orderOf (u:ZMod p)) (hs : ∀ i< H,SPImage B ((u:ZMod m)^i)⊆P)
    (hp : P.card≤ Y*B.card) (hx : X.Nonempty) (hxb : X⊆B)
    (hk : B.card≤ K*X.card) (hd : (X-X).card≤ D*X.card)
    (hK : 0< K) (hY : 0< Y) (hD : 0< D) (he : 2*(Y*K)*D^2≤ E)
    (hh : 4*(Y*K)≤ H) (hl : (2*(Y*K))^(l+1)*m< H^(l+1))
    (h1 : 2*SPDepth E (5*l+2)*B.card< m)
    (h2 : 2*SPDepth E (5*l+2)*K^2*m.primeFactors.card*Y≤ H) : False := by
  have : Fact (1< m) := ⟨hm⟩
  have h0 := lt_of_lt_of_le (by positivity : 0<4*(Y*K)) hh
  have h3 (i : ℕ) (hi : i∈range H) : SPImage X ((u:ZMod m)^i) ⊆ P :=
    (image_mono (fun z => (u:ZMod m)^i*z) hxb).trans (hs i (mem_range.mp hi))
  have h4 : P.card≤ Y*K*X.card := by
    rw [mul_assoc]
    exact hp.trans (Nat.mul_le_mul_left _ hk)
  obtain ⟨T,ht,ht0,hfit⟩ := spm_many (fun i => (u:ZMod m)^i) (nonempty_range_iff.mpr h0.ne')
    hx (fun i _ => hu.pow i)
    (fun _ hi _ hj => spm_separate ho (mem_range.mp hi) (mem_range.mp hj)) h3 h4 hd
  rw [card_range] at ht
  have h5 : D≤ E := by
    apply le_trans _ he
    exact (Nat.le_self_pow (by decide : 2≠0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  apply spk_subfamily (B:=B) (T:=T) (D:=E) (l:=l) hx hxb hK hk
    (hd.trans (Nat.mul_le_mul_right _ h5)) (hD.trans_le h5) _ ht0
    (fun a ha => spc_relax (hfit a ha) he) _ h1
  · apply le_of_mul_le_mul_right _ h0
    calc
      _ = (2*SPDepth E (5*l+2)*K^2)*(H*SPBad B) := by ring
      _ ≤ (2*SPDepth E (5*l+2)*K^2)*(m.primeFactors.card*P.card*B.card) :=
        Nat.mul_le_mul_left _ (spm_bad hu hb ho hs)
      _ ≤ (2*SPDepth E (5*l+2)*K^2)*(m.primeFactors.card*(Y*B.card)*B.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
      _ = B.card^2*(2*SPDepth E (5*l+2)*K^2*m.primeFactors.card*Y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  · apply le_of_mul_le_mul_left _ (by positivity : 0<2*(Y*K))
    rw [show 2*(Y*K)*2=4*(Y*K) by ring]
    exact hh.trans ht
  · have h6 := hl.trans_le (Nat.pow_le_pow_left ht (l+1))
    rw [mul_pow (2*(Y*K)) T.card] at h6
    exact lt_of_mul_lt_mul_left h6 (Nat.zero_le _)

end

open Finset
open scoped ComplexConjugate

noncomputable def SPPhi (z : ℂ) := conj z / (‖z‖:ℂ)

theorem spp_unit (z : ℂ) : ‖SPPhi z‖ ≤ 1 := by
  rw [SPPhi,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : ‖z‖=0
  · simp [h]
  rw [div_self h]

theorem spp_real (z : ℂ) : SPPhi z * z = (‖z‖:ℂ) := by
  by_cases hz : z=0
  · simp [hz]
  rw [SPPhi,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀]
  exact_mod_cast norm_ne_zero_iff.mpr hz

section
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m]

theorem spp_abs (X : I → ZMod m) (t : ZMod m) : ‖revSum X t‖≤ Fintype.card I := by
  apply le_trans (norm_sum_le _ _)
  simp

theorem spp_corr (X : I → ZMod m) (f : ZMod m → ℂ)
    (hf : ∀ z, ‖f z‖≤1) (s t : ZMod m) :
    (∑ i, f s*ZMod.stdAddChar (s*X i)*conj (f t*ZMod.stdAddChar (t*X i))).re
      ≤ ‖revSum X (s-t)‖ := by
  have he : ∑ i, f s*ZMod.stdAddChar (s*X i)*conj (f t*ZMod.stdAddChar (t*X i)) =
      (f s*conj (f t))*revSum X (s-t) := by
    rw [revSum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul (starRingEnd ℂ)]
    ring
  rw [he]
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (hf _) (norm_nonneg _) (hf _))

theorem spp_energy (X : I → ZMod m) (B : Finset (ZMod m)) :
    (∑ s∈B, ‖revSum X s‖)^2 ≤
      (Fintype.card I:ℝ)*∑ s∈B,∑ t∈B, ‖revSum X (s-t)‖ := by
  let f := fun s => SPPhi (revSum X s)
  let Z := fun i s => f s*ZMod.stdAddChar (s*X i)
  have he : ∑ i,∑ s∈B,Z i s = ((∑ s∈B, ‖revSum X s‖ : ℝ):ℂ) := by
    rw [sum_comm,Complex.ofReal_sum]
    apply sum_congr rfl
    intro s _
    unfold Z f
    rw [← mul_sum]
    exact spp_real _
  have ha := rse_cauchy univ (fun i => ∑ s∈B,Z i s)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),card_univ] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hq (i : I) : ‖∑ s∈B,Z i s‖^2 =
      ∑ s∈B,∑ t∈B,(Z i s*conj (Z i t)).re := by
    rw [Complex.sq_norm,←Complex.ofReal_re (Complex.normSq _),←Complex.mul_conj]
    simp only [map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  simp_rw [hq]
  rw [sum_comm]
  refine sum_le_sum (fun s _ => ?_)
  rw [sum_comm]
  refine sum_le_sum (fun t _ => ?_)
  rw [← Complex.re_sum]
  exact spp_corr X f (fun _ => spp_unit _) _ _

theorem spp_bias {X : I → ZMod m} {B : Finset (ZMod m)} {D : ℕ}
    (hn : 0< Fintype.card I) (hb : ∀ t∈B,(Fintype.card I:ℝ)≤ D*‖revSum X t‖) :
    (B.card:ℝ)^2*Fintype.card I ≤ (D:ℝ)^2*∑ s∈B,∑ t∈B,‖revSum X (s-t)‖ := by
  have h0 : (0:ℝ)< Fintype.card I := by exact_mod_cast hn
  have h := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h
  apply le_of_mul_le_mul_left _ h0
  calc
    _ = ((B.card:ℝ)*Fintype.card I)^2 := by ring
    _ ≤ ((D:ℝ)*∑ s∈B,‖revSum X s‖)^2 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ (D:ℝ)^2*((Fintype.card I:ℝ)*∑ s∈B,∑ t∈B, ‖revSum X (s-t)‖) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (spp_energy _ _) (by positivity)
    _ = _ := by ring

noncomputable def SPLarge (X : I → ZMod m) (D : ℕ) : Finset (ZMod m) :=
  univ.filter (fun t => IsUnit t ∧ (Fintype.card I:ℝ)≤ D*‖revSum X t‖)

theorem spp_mem {X : I → ZMod m} {D : ℕ} {t : ZMod m} :
    t∈SPLarge X D ↔ IsUnit t ∧ (Fintype.card I:ℝ)≤ D*‖revSum X t‖ := by
  simp only [SPLarge,mem_filter,mem_univ,true_and]

theorem spp_size {X : I → ZMod m} (D : ℕ) {w : ℕ}
    (hn : 0< Fintype.card I) (hx : RSEBound X w) :
    (SPLarge X D).card*Fintype.card I ≤ D^2*m*w := by
  let B := SPLarge X D
  have h1 : (B.card:ℝ)*(Fintype.card I:ℝ)^2 ≤ (D:ℝ)^2*∑ s,‖revSum X s‖^2 := by
    rw [←nsmul_eq_mul,←sum_const,mul_sum]
    refine le_trans (sum_le_sum (s:=B) (g:=fun s => (D:ℝ)^2*‖revSum X s‖^2) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity))
    intro s hs
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (spp_mem.mp hs).2 _
  have h2 : (B.card:ℝ)*Fintype.card I≤ (D:ℝ)^2*m*w := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ)< Fintype.card I)
    calc
      _ = (B.card:ℝ)*(Fintype.card I:ℝ)^2 := by ring
      _ ≤ (D:ℝ)^2*((m:ℝ)*Fintype.card I*w) :=
        h1.trans (mul_le_mul_of_nonneg_left (rse_orthogonal hx) (by positivity))
      _ = _ := by ring
  exact_mod_cast h2

end

section
variable {m : ℕ} [NeZero m]

def SPOrbit (m u n : ℕ) : Fin n → ZMod m := fun i => (u:ZMod m)^i.val

omit [NeZero m] in
theorem spp_multi {u R : ℕ} (n : ℕ) (hu : IsUnit (u:ZMod m))
    (hr : 0< R) (ho : R≤ orderOf (u:ZMod m)) :
    RSEBound (SPOrbit m u n) (n/R+1) := by
  intro t
  let S := univ.filter (fun i : Fin n => SPOrbit m u n i=t)
  let f := fun i : Fin n => i.val/R
  have hm : Set.MapsTo f ↑S ↑(range (n/R+1)) := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  have hi : Set.InjOn f ↑S := by
    intro i hi j hj e
    have he : (u:ZMod m)^i.val=(u:ZMod m)^j.val :=
      ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
    change i.val/R=j.val/R at e
    have h1 (r : ℕ) : (u:ZMod m)^r = (u:ZMod m)^(r%R)*(u:ZMod m)^(R*(r/R)) := by
      rw [←pow_add,Nat.mod_add_div]
    rw [h1 i.val,h1 j.val,e] at he
    have h2 := (hu.pow _).mul_left_inj.mp he
    have h3 : i.val%R=j.val%R := pow_injOn_Iio_orderOf
      ((Nat.mod_lt _ hr).trans_le ho) ((Nat.mod_lt _ hr).trans_le ho) h2
    exact Fin.ext ((Nat.mod_add_div i.val R).symm.trans
      (by rw [h3,e,Nat.mod_add_div]))
  simpa only [card_range] using card_le_card_of_injOn f hm hi

theorem spp_orbit_bound {n u R : ℕ} (D : ℕ) (hu : IsUnit (u:ZMod m))
    (hr : 0< R) (hn : R≤ n) (ho : R≤ orderOf (u:ZMod m)) :
    (SPLarge (SPOrbit m u n) D).card*R ≤ 2*D^2*m := by
  have h := spp_size D (by simpa only [Fintype.card_fin] using hr.trans_le hn)
    (spp_multi n hu hr ho)
  rw [Fintype.card_fin] at h
  apply le_of_mul_le_mul_right _ (hr.trans_le hn)
  calc
    _ = (SPLarge (SPOrbit m u n) D).card*n*R := by ring
    _ ≤ D^2*m*(n/R+1)*R := Nat.mul_le_mul_right _ h
    _ = D^2*m*(n/R*R+R) := by ring
    _ ≤ D^2*m*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self n R) hn)
    _ = _ := by ring

theorem spp_window (u n i : ℕ) (t : ZMod m) :
    ‖revSum (SPOrbit m u n) t-revSum (SPOrbit m u n) ((u:ZMod m)^i*t)‖ ≤ 2*(i:ℝ) := by
  let z := fun j : ℕ => ZMod.stdAddChar (t*(u:ZMod m)^j)
  have h := rse_window z (fun j => cb_norm _) i n
  have he (j : Fin n) : z (j.val+i)=ZMod.stdAddChar ((u:ZMod m)^i*t*SPOrbit m u n j) := by
    unfold z SPOrbit
    rw [pow_add]
    congr 1
    ring
  simp_rw [he] at h
  exact h

theorem spp_order {u R : ℕ} (hm : 1< m) (hu : IsUnit (u:ZMod m))
    (ho : ∀ p∈m.primeFactors,R≤ orderOf (u:ZMod p)) :
    R≤ orderOf (u:ZMod m) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have h := orderOf_map_dvd (ZMod.castHom hd (ZMod p)).toMonoidHom (u:ZMod m)
  change orderOf (ZMod.castHom hd (ZMod p) (u:ZMod m)) ∣ orderOf (u:ZMod m) at h
  rw [map_natCast] at h
  exact (ho p (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩)).trans
    (Nat.le_of_dvd hu.isOfFinOrder.orderOf_pos h)

theorem spp_translate {u n D i : ℕ} {t : ZMod m}
    (hu : IsUnit (u:ZMod m)) (hd : 0< D) (hi : 4*D*i≤ n)
    (ht : t∈SPLarge (SPOrbit m u n) D) :
    (u:ZMod m)^i*t∈SPLarge (SPOrbit m u n) (4*D^2) := by
  obtain ⟨ht0,h1⟩ := spp_mem.mp ht
  refine spp_mem.mpr ⟨(hu.pow i).mul ht0,?_⟩
  rw [Fintype.card_fin] at h1 ⊢
  let a := revSum (SPOrbit m u n) t
  let b := revSum (SPOrbit m u n) ((u:ZMod m)^i*t)
  have h2 : ‖a‖-‖b‖≤ 2*(i:ℝ) :=
    (norm_sub_norm_le _ _).trans (spp_window _ _ _ _)
  have h3 : (4:ℝ)*D*i≤ n := by exact_mod_cast hi
  have h4 : (2:ℝ)*D ≤ ((4*D^2:ℕ):ℝ) := by
    exact_mod_cast (show 2*D≤4*D^2 by nlinarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right h4 (norm_nonneg b))
  change (n:ℝ)≤ (D:ℝ)*‖a‖ at h1
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤ D)]

end

section
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m]

theorem spp_one (X : I → ZMod m) (A : ℕ) (t : ZMod m) :
    (A:ℝ)*‖revSum X t‖ ≤ (Fintype.card I:ℝ)*
      (1+A*((if IsUnit t then 0 else 1)+(if t∈SPLarge X A then 1 else 0))) := by
  have h : (A:ℝ)*‖revSum X t‖≤ (A:ℝ)*Fintype.card I :=
    mul_le_mul_of_nonneg_left (spp_abs X t) (by positivity)
  have hn : (0:ℝ)≤ Fintype.card I := by positivity
  by_cases ht : t∈SPLarge X A
  · rw [if_pos ht,if_pos (spp_mem.mp ht).1]
    linarith only [h,hn]
  rw [if_neg ht]
  by_cases hu : IsUnit t
  · rw [if_pos hu]
    have he := lt_of_not_ge (fun h0 => ht (spp_mem.mpr ⟨hu,h0⟩))
    linarith only [he]
  rw [if_neg hu]
  linarith only [h,hn]

theorem spp_edges (X : I → ZMod m) (B : Finset (ZMod m)) (A : ℕ) :
    (A:ℝ)*(∑ s∈B,∑ t∈B, ‖revSum X (s-t)‖) ≤ (Fintype.card I:ℝ)*
      ((B.card:ℝ)^2+A*((SPBad B:ℝ)+↑(∑ s∈B,(SPRow B (SPLarge X A) s).card))) := by
  have hr (s : ZMod m) : ∑ t∈B,(if s-t∈SPLarge X A then (1:ℝ) else 0) =
      (SPRow B (SPLarge X A) s).card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have he := sum_le_sum (s:=B) (fun s _ => sum_le_sum (s:=B)
    (fun t _ => spp_one X A (s-t)))
  apply le_trans (le_of_eq (by simp only [mul_sum])) (he.trans (le_of_eq ?_))
  simp only [←mul_sum,sum_add_distrib,hr,sum_const,nsmul_eq_mul,mul_one,SPBad,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sq]

theorem spp_dense {X : I → ZMod m} {B : Finset (ZMod m)} {D : ℕ}
    (hn : 0< Fintype.card I) (hb : ∀ t∈B,(Fintype.card I:ℝ)≤ D*‖revSum X t‖)
    (hbad : 4*D^2*SPBad B≤2*B.card^2) :
    B.card^2≤4*D^2*(∑ s∈B,(SPRow B (SPLarge X (4*D^2)) s).card) := by
  let N := Fintype.card I
  let A := 4*D^2
  let e := ∑ s∈B,(SPRow B (SPLarge X A) s).card
  have h1 : (4:ℝ)*B.card^2*N ≤ (N:ℝ)*
      ((B.card:ℝ)^2+A*((SPBad B:ℝ)+(e:ℝ))) := by
    apply le_trans _ (spp_edges X B A)
    unfold A N
    push_cast
    linarith only [spp_bias hn hb]
  have h2 : 4*B.card^2 ≤ B.card^2+A*(SPBad B+e) := by
    have h3 : 4*B.card^2*N≤ N*(B.card^2+A*(SPBad B+e)) := by exact_mod_cast h1
    rw [mul_comm _ N] at h3
    exact le_of_mul_le_mul_left h3 hn
  change A*SPBad B≤2*B.card^2 at hbad
  change B.card^2≤ A*e
  linarith only [h2,hbad]

end

open Finset
open scoped Pointwise

structure SPScale (m W R Y D H K E l : ℕ) : Prop where
  pos : 0< D
  posY : 0< Y
  posK : 0< K
  span : 4*D*H≤ R
  short : 4*(Y*K)≤ H
  many : (2*(Y*K))^(l+1)*m < H^(l+1)
  loss : 4*D^2*W*Y≤ H
  cover : 4*(4*D^2)≤ K
  fit : 2*(Y*K)*(65536*(4*D^2)^6*Y^4)^2≤ E
  size : 2*SPDepth E (5*l+2)*(2*D^2)< R
  bad : 2*SPDepth E (5*l+2)*K^2*W*Y≤ H

section
variable {m W R Y D H K E l : ℕ} [NeZero m]

theorem spa_fault {B P : Finset (ZMod m)} {u : ℕ} (hu : IsUnit (u:ZMod m))
    (hb : ∀ x∈B,IsUnit x) (hs : ∀ i< H,SPImage B ((u:ZMod m)^i)⊆P)
    (ho : ∀ p∈m.primeFactors,H≤ orderOf (u:ZMod p))
    (hp : P.card≤ Y*B.card) (h0 : 0< H) (h : 4*D^2*m.primeFactors.card*Y≤ H) :
    4*D^2*SPBad B≤2*B.card^2 := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = 4*D^2*(H*SPBad B) := by ring
    _ ≤ 4*D^2*(m.primeFactors.card*P.card*B.card) :=
      Nat.mul_le_mul_left _ (spm_bad hu hb ho hs)
    _ ≤ 4*D^2*(m.primeFactors.card*(Y*B.card)*B.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    _ = B.card^2*(4*D^2*m.primeFactors.card*Y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem spa_grow {u n : ℕ} (hm : 1< m) (hu : IsUnit (u:ZMod m))
    (hn : R≤ n) (ho : ∀ p∈m.primeFactors, R≤ orderOf (u:ZMod p))
    (hw : m.primeFactors.card≤ W) (hc : SPScale m W R Y D H K E l)
    (hb : (SPLarge (SPOrbit m u n) D).Nonempty) :
    Y*(SPLarge (SPOrbit m u n) D).card < (SPLarge (SPOrbit m u n) (4*D^2)).card := by
  let Z := SPOrbit m u n
  let B := SPLarge Z D
  let P := SPLarge Z (4*D^2)
  have hD := hc.pos
  have hY := hc.posY
  have hK := hc.posK
  have hh : 0< H := (by positivity : 0<4*(Y*K)).trans_le hc.short
  have hhr : H≤ R := (Nat.le_mul_of_pos_left _ (by positivity : 0<4*D)).trans hc.span
  have hr := hh.trans_le hhr
  have hunit (t : ZMod m) (ht : t∈B) := (spp_mem.mp ht).1
  have hsmall (p : ℕ) (hp : p∈m.primeFactors) := hhr.trans (ho p hp)
  have hs (i : ℕ) (hi : i< H) : SPImage B ((u:ZMod m)^i)⊆P := by
    intro s h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact spp_translate hu hD ((Nat.mul_le_mul_left _ hi.le).trans (hc.span.trans hn)) ht
  by_contra! h
  change P.card≤ Y*B.card at h
  have hbad := spa_fault hu hunit hs hsmall h hh ((Nat.mul_le_mul_right Y
    (Nat.mul_le_mul_left (4*D^2) hw)).trans hc.loss)
  have hden := spp_dense (X:=Z) (by simpa only [Fintype.card_fin] using hr.trans_le hn)
    (fun _ ht => (spp_mem.mp ht).2) hbad
  obtain ⟨X,hxb,hx,hk,hd⟩ := spg_extract hb hden h
  have hsize : 2*SPDepth E (5*l+2)*B.card< m := by
    apply lt_of_mul_lt_mul_right _ hr.le
    calc
      _ = 2*SPDepth E (5*l+2)*(B.card*R) := mul_assoc _ _ _
      _ ≤ 2*SPDepth E (5*l+2)*(2*D^2*m) := Nat.mul_le_mul_left _
        (spp_orbit_bound D hu hr hn (spp_order hm hu ho))
      _ = 2*SPDepth E (5*l+2)*(2*D^2)*m := (mul_assoc _ _ _).symm
      _ < R*m := Nat.mul_lt_mul_of_pos_right hc.size (NeZero.pos _)
      _ = _ := mul_comm _ _
  exact spm_obstruction hm hu hunit hsmall hs h hx hxb
    (hk.trans (Nat.mul_le_mul_right _ hc.cover)) hd hK hY (by positivity) hc.fit
    hc.short hc.many hsize ((Nat.mul_le_mul_right Y (Nat.mul_le_mul_left _ hw)).trans hc.bad)

end

def SPHeight (l : ℕ) := 96*8^(5*l+2)+20

theorem spa_many {Y b d m : ℕ} (hy : 2≤ Y) (hb : 20≤ b) (hm : m≤ Y^(4*b*d)) :
    (2*(Y*Y^6))^(8*d+1)*m < (Y^b)^(8*d+1) := by
  have h1 : 2*(Y*Y^6) ≤ Y^8 := by
    calc
      _ ≤ Y*(Y*Y^6) := Nat.mul_le_mul_right _ hy
      _ = Y^8 := by ring
  calc
    _ ≤ (Y^8)^(8*d+1)*Y^(4*b*d) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) hm
    _ < _ := by
      rw [←pow_mul,←pow_add,←pow_mul]
      apply Nat.pow_lt_pow_right (by omega : 1< Y)
      nlinarith only [hb,Nat.mul_le_mul_right d hb]

theorem spa_cost {Y D : ℕ} (hy : 2≤ Y) (hd : D≤ Y) :
    2*(Y*Y^6)*(65536*(4*D^2)^6*Y^4)^2≤ Y^96 := by
  have h1 : 4*D^2 ≤ Y^4 := by
    calc
      _ ≤ Y^2*Y^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hy 2) (Nat.pow_le_pow_left hd 2)
      _ = _ := by ring
  have h2 : 65536*(4*D^2)^6*Y^4 ≤ Y^44 := by
    calc
      _ ≤ Y^16*(Y^4)^6*Y^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left hy 16) (Nat.pow_le_pow_left h1 _))
      _ = _ := by ring
  calc
    _ ≤ Y*(Y*Y^6)*(Y^44)^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hy)
      (Nat.pow_le_pow_left h2 _)
    _ = _ := by ring

theorem spa_depth {Y D W l : ℕ} (hy : 2≤ Y) (hd : D≤ Y) (hw : W≤ Y) :
    2*SPDepth (Y^96) (5*l+2)*(2*D^2)< Y^(SPHeight l) ∧
    2*SPDepth (Y^96) (5*l+2)*(Y^6)^2*W*Y≤ Y^(SPHeight l) := by
  let a := 96*8^(5*l+2)
  have he : SPDepth (Y^96) (5*l+2)=Y^a := (pow_mul Y 96 _).symm
  rw [he]
  constructor
  · calc
      _ ≤ Y*Y^a*(Y*Y^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hy)
        (Nat.mul_le_mul hy (Nat.pow_le_pow_left hd _))
      _ = Y^(a+4) := by rw [pow_add];ring
      _ < Y^(a+20) := Nat.pow_lt_pow_right (by omega) (by omega)
  · calc
      _ ≤ Y*Y^a*(Y^6)^2*Y*Y := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)) hw)
      _ = Y^(a+15) := by rw [pow_add];ring
      _ ≤ Y^(a+20) := Nat.pow_le_pow_right (by omega) (by omega)

theorem spa_scale {Y D d R m : ℕ} (hy : 2≤ Y) (hd : D≤ Y) (hp : 0< D) (hw : d≤ Y)
    (hr : Y^(2*SPHeight (8*d))≤ R) (hm : m≤ Y^(4*SPHeight (8*d)*d)) :
    SPScale m d R Y D (Y^SPHeight (8*d)) (Y^6) (Y^96) (8*d) := by
  let b := SPHeight (8*d)
  have hb : 20≤ b := Nat.le_add_left _ _
  have hy0 : 0< Y := by omega
  have hs (j : ℕ) (hj : j≤20) : Y^j ≤ Y^b := Nat.pow_le_pow_right hy0 (hj.trans hb)
  have hd2 : 4*D^2 ≤ Y^4 := by
    calc
      _ ≤ Y^2*Y^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hy 2) (Nat.pow_le_pow_left hd 2)
      _ = _ := by ring
  have he : Y^b*Y^b ≤ R := by
    rw [←pow_add,←two_mul]
    exact hr
  have h0 : Y^b≤ R := (Nat.le_mul_of_pos_left _ (by positivity)).trans he
  refine ⟨hp,hy0,by positivity,?_,?_,spa_many hy hb hm,?_,?_,spa_cost hy hd,
    (spa_depth hy hd hw).1.trans_le h0,(spa_depth hy hd hw).2⟩
  · apply le_trans _ he
    apply Nat.mul_le_mul_right
    calc
      _ ≤ Y^2*Y := Nat.mul_le_mul (Nat.pow_le_pow_left hy 2) hd
      _ = Y^3 := by ring
      _ ≤ _ := hs 3 (by decide)
  · calc
      _ ≤ Y^2*(Y*Y^6) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 2)
      _ = Y^9 := by ring
      _ ≤ _ := hs 9 (by decide)
  · calc
      _ ≤ Y^4*Y*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul hd2 hw)
      _ = Y^6 := by ring
      _ ≤ _ := hs 6 (by decide)
  · calc
      _ ≤ Y^2*Y^4 := Nat.mul_le_mul (Nat.pow_le_pow_left hy 2) hd2
      _ = _ := by ring

theorem spa_root {b Z R : ℕ} (hb : 0< b) (hz : 2≤ Z) (hr : Z^(2*b)≤ R) :
    ∃ Y, Z≤ Y ∧ Y^(2*b)≤ R ∧ R≤ Y^(4*b) := by
  let A := fun k : ℕ => k^(2*b)≤ R
  let Y := Nat.findGreatest A R
  have he (z : ℕ) : z≤ z^(2*b) := Nat.le_self_pow (by positivity) z
  have hzr := (he Z).trans hr
  have hy : Z≤ Y := Nat.le_findGreatest (P:=A) hzr hr
  have h1 : Y^(2*b)≤ R := Nat.findGreatest_spec (P:=A) hzr hr
  have h2 : R< (Y+1)^(2*b) := by
    by_contra! h
    have h3 : Y+1≤ Y := Nat.le_findGreatest (P:=A) ((he _).trans h) h
    omega
  refine ⟨Y,hy,h1,h2.le.trans ?_⟩
  rw [show 4*b=2*(2*b) by omega,pow_mul Y 2 (2*b)]
  exact Nat.pow_le_pow_left (by nlinarith [hz.trans hy] : Y+1≤ Y^2) _

theorem spa_primes {m R d u : ℕ} (hm : 1< m) (hr : 1< R) (hc : m≤ R^d)
    (ho : ∀ p∈m.primeFactors,R≤ orderOf (u:ZMod p)) : m.primeFactors.card≤ d := by
  have h (p : ℕ) (hp : p∈m.primeFactors) : R≤ p := by
    have : NeZero p := ⟨(Nat.mem_primeFactors.mp hp).1.ne_zero⟩
    exact (ho p hp).trans (by simpa only [ZMod.card] using (orderOf_le_card_univ (x:=(u:ZMod p))))
  have hb : R^m.primeFactors.card ≤ R^d := by
    rw [←prod_const]
    exact (prod_le_prod' h).trans ((Nat.le_of_dvd (by omega : 0< m)
      (Nat.prod_primeFactors_dvd m)).trans hc)
  exact (Nat.pow_le_pow_iff_right hr).mp hb

def SPFee (C : ℕ) : ℕ → ℕ
  | 0 => C
  | i+1 => 4*(SPFee C i)^2

theorem spa_mono (C : ℕ) : Monotone (SPFee C) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [SPFee]
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<4))

theorem spa_exhaust {m Y C r : ℕ} [NeZero m] {I : Type} [Fintype I] (Z : I → ZMod m)
    (hy : 2≤ Y) (hm : m≤ Y^r)
    (hg : ∀ i≤ r, (SPLarge Z (SPFee C i)).Nonempty →
      Y*(SPLarge Z (SPFee C i)).card < (SPLarge Z (SPFee C (i+1))).card) :
    ¬(SPLarge Z C).Nonempty := by
  intro h
  have hy0 : 0< Y := by omega
  have hb (i : ℕ) (hi : i≤ r+1) : Y^i≤ (SPLarge Z (SPFee C i)).card := by
    induction i with
    | zero =>
      rw [pow_zero,SPFee]
      exact card_pos.mpr h
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hg i (by omega) (card_pos.mp ((pow_pos hy0 i).trans_le h1))
      rw [pow_succ']
      exact (Nat.mul_le_mul_left Y h1).trans h2.le
  have h1 := (hb (r+1) le_rfl).trans (card_le_univ _)
  rw [ZMod.card] at h1
  exact (Nat.pow_lt_pow_right (by omega : 1< Y) (Nat.lt_succ_self r)).not_ge (h1.trans hm)

def SPLimit (d C : ℕ) :=
  (max 2 (max d (SPFee C (4*SPHeight (8*d)*d))))^(2*SPHeight (8*d))

theorem spa_cancel {m u n R C d : ℕ} [NeZero m] (hm : 1< m) (hu : IsUnit (u:ZMod m))
    (hC : 0< C) (hr : SPLimit d C≤ R) (hn : R≤ n) (hc : m≤ R^d)
    (ho : ∀ p∈m.primeFactors,R≤ orderOf (u:ZMod p)) {t : ZMod m} (ht : IsUnit t) :
    (C:ℝ)*‖revSum (SPOrbit m u n) t‖< n := by
  let b := SPHeight (8*d)
  let r := 4*b*d
  have hb : 0< b := by unfold b SPHeight;omega
  obtain ⟨Y,hY,hlo,hup⟩ := spa_root (Z:=max 2 (max d (SPFee C r))) hb (le_max_left _ _) hr
  obtain ⟨hy,hy'⟩ := max_le_iff.mp hY
  obtain ⟨hd,hfee⟩ := max_le_iff.mp hy'
  have hyR : Y≤ R := (Nat.le_self_pow (by positivity : 2*b≠0) _).trans hlo
  have hw := spa_primes hm (lt_of_lt_of_le (by omega : 1< Y) hyR) hc ho
  have hm' : m≤ Y^r := hc.trans ((Nat.pow_le_pow_left hup d).trans (pow_mul Y _ _).symm.le)
  by_contra! h
  apply spa_exhaust (C:=C) (SPOrbit m u n) hy hm' _ (show
    (SPLarge (SPOrbit m u n) C).Nonempty from
      ⟨t,spp_mem.mpr ⟨ht,by simpa only [Fintype.card_fin] using h⟩⟩)
  intro i hi hi0
  have h0 : 0< SPFee C i := lt_of_lt_of_le (by rwa [SPFee] : 0< SPFee C 0)
    (spa_mono C (Nat.zero_le _))
  exact spa_grow hm hu hn ho hw
    (spa_scale hy ((spa_mono C hi).trans hfee) h0 hd hlo hm') hi0

open Finset

noncomputable def SPOrd (p : ℕ) := orderOf (3:ZMod p)

theorem spb_gap {C W R a : ℕ} (hr : 0< R) (ha : 0< a) (hw : W.primeFactors.card≤ C) :
    ∃ P, R≤ P ∧ P≤ R^(a^C) ∧ ∀ p∈W.primeFactors, SPOrd p≤ P ∨ P^a< SPOrd p := by
  let f := fun j : ℕ => R^(a^j)
  have hf : Monotone f := fun _ _ h => Nat.pow_le_pow_right hr (Nat.pow_le_pow_right ha h)
  have hf0 : ∀ i, f (i+1)=f i^a := by intro i;unfold f;rw [pow_succ,pow_mul]
  have h : ∃ i∈range (C+1),∀ p∈W.primeFactors, SPOrd p≤ f i ∨ f (i+1)< SPOrd p := by
    by_contra! hn
    choose! z hz hl hu using hn
    have hi (i : ℕ) (h1 : i∈range (C+1)) (j : ℕ) (h2 : j∈range (C+1))
        (he : z i=z j) : j≤ i := by
      by_contra! hlt
      have h3 := (hu i h1).trans (hf (Nat.succ_le_of_lt hlt))
      rw [he] at h3
      exact (hl j h2).not_ge h3
    have hin : Set.InjOn z ↑(range (C+1)) := fun i hi0 j hj h =>
      le_antisymm (hi j hj i hi0 h.symm) (hi i hi0 j hj h)
    have hc := (card_le_card_of_injOn z (s:=range (C+1)) (t:=W.primeFactors)
      (fun i hi0 => hz i hi0) hin).trans hw
    rw [card_range] at hc
    omega
  obtain ⟨i,hi,hi0⟩ := h
  rw [hf0] at hi0
  refine ⟨f i,?_,hf (Nat.le_of_lt_succ (mem_range.mp hi)),hi0⟩
  exact Nat.le_self_pow (pow_pos ha i).ne' R

theorem spb_factor {W p : ℕ} {S : Finset ℕ} (hs : S⊆W.primeFactors)
    (hp : p.Prime) (hd : p∣∏ z∈S,z^W.factorization z) : p∈S := by
  obtain ⟨z,hz,hdz⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := ((Nat.mem_primeFactors.mp (hs hz)).1.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdz)
  exact he ▸ hz

theorem spb_split {W P : ℕ} (hw : 0< W) :
    ∃ D m, W=D*m ∧ D.Coprime m ∧
      (∀ p : ℕ,p.Prime → p∣D → SPOrd p≤ P) ∧
      (∀ p : ℕ,p.Prime → p∣m → P< SPOrd p) := by
  let S := W.primeFactors.filter (fun z => SPOrd z≤ P)
  let T := W.primeFactors.filter (fun z => ¬SPOrd z≤ P)
  let D := ∏ z∈S,z^W.factorization z
  let m := ∏ z∈T,z^W.factorization z
  have he : W=D*m := by
    unfold D m S T
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hw.ne'
  have h1 (p : ℕ) (hp : p.Prime) (hd : p∣D) : SPOrd p≤ P :=
    (mem_filter.mp (spb_factor (S:=S) (filter_subset _ _) hp hd)).2
  have h2 (p : ℕ) (hp : p.Prime) (hd : p∣m) : P< SPOrd p :=
    lt_of_not_ge (mem_filter.mp (spb_factor (S:=T) (filter_subset _ _) hp hd)).2
  refine ⟨D,m,he,?_,h1,h2⟩
  by_contra hn
  obtain ⟨p,hp,hd,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (h2 p hp hm).not_ge (h1 p hp hd)

def SPSpan (C : ℕ) := ((4*C+1)^C*(4*C)+6)*(4*C+1)

theorem spb_bound {W R L D C P : ℕ} (hr : 2≤ R) (hw : R^(2*SPSpan C)≤ W)
    (hl : W≤ L^(4*C)) (hd : 0< D) (hp : P≤ R^((4*C+1)^C)) (hs : D≤ P^(4*C)) :
    16*R^2*D≤ L ∧ D< W := by
  have hr0 : 0< R := by omega
  have h1 : D≤ R^((4*C+1)^C*(4*C)) := by
    rw [pow_mul R ((4*C+1)^C)]
    exact hs.trans (Nat.pow_le_pow_left hp _)
  have h2 : 16*R^2*D ≤ R^((4*C+1)^C*(4*C)+6) := by
    calc
      _ ≤ R^4*R^2*R^((4*C+1)^C*(4*C)) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 4)) h1
      _ = _ := by rw [pow_add];ring
  have h3 : (16*R^2*D)^(4*C+1)≤ W := by
    apply le_trans (Nat.pow_le_pow_left h2 _)
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hr0
      (Nat.le_mul_of_pos_left (SPSpan C) (by decide : 0<2))).trans hw
  have h4 := (Nat.le_self_pow (Nat.succ_ne_zero (4*C)) _).trans h3
  have h5 : 1<16*R^2 := by nlinarith
  have h6 : D<16*R^2*D := by simpa using Nat.mul_lt_mul_of_pos_right h5 hd
  have h7 : 1< W := (lt_of_le_of_lt hd h6).trans_le h4
  have h8 : 0< L := by
    by_contra! h
    have h9 := hl.trans (Nat.pow_le_pow_left (show L≤1 by omega) _)
    rw [one_pow] at h9
    omega
  refine ⟨?_,h6.trans_le h4⟩
  by_contra! h
  exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero (4*C))).not_ge
    (h3.trans (hl.trans (Nat.pow_le_pow_right h8 (Nat.le_succ _))))

theorem spb_order {p W P R C d : ℕ} (hp : p.Prime) (hd : p∣W)
    (hc : Nat.Coprime 3 W) (h3 : 0< d) (hr : R≤ P) (hs : d≤ P^(4*C)) (h : P^(4*C+1)< SPOrd p) :
    R≤ orderOf ((3^d:ℕ):ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let t := orderOf ((3^d:ℕ):ZMod p)
  have h1 : IsUnit ((3^d:ℕ):ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((hc.of_dvd_right hd).pow_left d)
  have h2 : SPOrd p∣d*t := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_mul]
    have he := pow_orderOf_eq_one ((3^d:ℕ):ZMod p)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,t] using he
  have h4 := h.trans_le (Nat.le_of_dvd (Nat.mul_pos h3 h1.isOfFinOrder.orderOf_pos) h2)
  rw [pow_succ] at h4
  by_contra! hn
  exact h4.not_ge (Nat.mul_le_mul hs (hn.le.trans hr))

structure SPSplit (W D m d R n e : ℕ) : Prop where
  eq : W=D*m
  small : 0< D
  large : 1< m
  cop : D.Coprime m
  stride : 0< d
  ret : D ∣ 3^d-1
  room : 2*R^2*d≤ n
  upper : m≤ R^e
  ord : ∀ p∈m.primeFactors, R≤ orderOf ((3^d:ℕ):ZMod p)

theorem spb_group {W C : ℕ} (hw : 0< W) (h : ∀ D H : ℕ,0< D → D∣W → 0< H →
    (∀ p : ℕ,p.Prime → p∣D → orderOf (3:ZMod p)≤ H) →
    D.primeFactors.card≤ C ∧ D≤ H^(4*C)) : W.primeFactors.card≤ C := by
  apply (h W W hw (dvd_refl W) hw ?_).1
  intro p hp hd
  have : NeZero p := ⟨hp.ne_zero⟩
  exact le_trans (by simpa only [ZMod.card] using
    (orderOf_le_card_univ (x:=(3:ZMod p)))) (Nat.le_of_dvd hw hd)

theorem spb_reduce {W C L Z : ℕ} (hz : 2≤ Z) (hw : Z^(2*SPSpan C)≤ W)
    (hl : W≤ L^(4*C)) (hc : Nat.Coprime 3 W)
    (h : ∀ D H : ℕ,0< D → D∣W → 0< H →
      (∀ p : ℕ,p.Prime → p∣D → orderOf (3:ZMod p)≤ H) →
      D.primeFactors.card≤ C ∧ D≤ H^(4*C)) :
    ∃ R D m d, Z≤ R ∧ SPSplit W D m d R (L/8) (4*SPSpan C) := by
  have hb : 0< SPSpan C := by unfold SPSpan; positivity
  have hw0 : 0< W := lt_of_lt_of_le (pow_pos (by omega : 0< Z) _) hw
  obtain ⟨R,hzr,hrw,hwr⟩ := spa_root hb hz hw
  have hr : 2≤ R := hz.trans hzr
  obtain ⟨P,hrp,hp,hg⟩ := spb_gap (by omega : 0< R) (by omega : 0<4*C+1) (spb_group hw0 h)
  obtain ⟨D,m,he,hcm,hd,hm⟩ := spb_split (P:=P) hw0
  have hdw : D∣W := ⟨m,he⟩
  have hmw : m∣W := ⟨D,he.trans (mul_comm _ _)⟩
  have hd0 := Nat.pos_of_dvd_of_pos hdw hw0
  have hs := (h D P hd0 hdw (by omega) hd).2
  obtain ⟨hroom,hlm⟩ := spb_bound hr hrw hl hd0 hp hs
  have hm1 : 1< m := by
    by_contra! hn
    exact hlm.not_ge (he.le.trans ((Nat.mul_le_mul_left D hn).trans (mul_one _).le))
  let d := orderOf (3:ZMod D)
  have : NeZero D := ⟨hd0.ne'⟩
  have h3 : IsUnit (3:ZMod D) := by
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right hdw)
  have hd1 : 0< d := h3.isOfFinOrder.orderOf_pos
  have hd2 : d≤ D := by simpa only [ZMod.card] using orderOf_le_card_univ (x:=(3:ZMod D))
  refine ⟨R,D,m,d,hzr,he,hd0,hm1,hcm,hd1,(arc_order _ _).mp (dvd_refl d),?_,
    (Nat.le_of_dvd hw0 hmw).trans hwr,?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    calc
      _ = 16*R^2*d := by ring
      _ ≤ 16*R^2*D := Nat.mul_le_mul_left _ hd2
      _ ≤ _ := hroom
  intro p hp0
  obtain ⟨hpp,hpm,_⟩ := Nat.mem_primeFactors.mp hp0
  have hpw := dvd_trans hpm hmw
  exact spb_order hpp hpw hc hd1 hrp (hd2.trans hs)
    ((hg p (Nat.mem_primeFactors.mpr ⟨hpp,hpw,hw0.ne'⟩)).resolve_left (hm p hpp hpm).not_ge)

open Finset

section
variable {W m D : ℕ} [NeZero W] [NeZero m]

theorem spj_lift (he : W=D*m) (hd : 0< D) (k : ℕ) :
    ZMod.stdAddChar ((D:ZMod W)*(k:ZMod W))=ZMod.stdAddChar (k:ZMod m) := by
  have h1 : (D:ZMod W)*(k:ZMod W)=↑((D:ℤ)*k) := by push_cast; rfl
  have h2 : (k:ZMod m)=↑(k:ℤ) := by push_cast; rfl
  rw [h1,h2,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  rw [he]
  push_cast
  have hD : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hM : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
  field_simp

theorem spj_phase (he : W=D*m) (hc : D.Coprime m) {t : ZMod W} (ht : IsUnit t) :
    ∃ b : ZMod m, IsUnit b ∧ ∃ c : ZMod W, c*D=0 ∧ t=c+D*(b.val:ZMod W) := by
  have hm : m∣W := ⟨D,he.trans (mul_comm _ _)⟩
  let π := ZMod.castHom hm (ZMod m)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  obtain ⟨v,hv⟩ := hu
  let b : ZMod m := ↑v⁻¹*π t
  let c := t-(D:ZMod W)*b.val
  have hb : IsUnit b := (v⁻¹).isUnit.mul (ht.map π)
  have hπ : π c=0 := by
    unfold c
    rw [map_sub,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    unfold b
    rw [←hv,←mul_assoc,show (v:ZMod m)*↑v⁻¹=1 from v.val_inv,one_mul,sub_self]
  have hm0 : m∣c.val := by
    rw [←ZMod.natCast_eq_zero_iff,←ZMod.cast_eq_val]
    exact hπ
  have h0 : c*D=0 := by
    have h : W∣c.val*D := by
      exact dvd_trans (dvd_of_eq (he.trans (mul_comm _ _))) (Nat.mul_dvd_mul hm0 (dvd_refl D))
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  exact ⟨b,hb,c,h0,(sub_add_cancel _ _).symm⟩

omit [NeZero m] [NeZero W] in
theorem spj_fixed {c : ZMod W} {u : ℕ} (h0 : c*D=0) (hu : 1≤ u) (hd : D∣u-1)
    (j : ℕ) : c*(u:ZMod W)^j=c := by
  obtain ⟨v,hv⟩ := hd
  have h1 : c*(u:ZMod W)=c := by
    have h2 : (u:ZMod W)=D*(v:ZMod W)+1 := by
      rw [show u=D*v+1 by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [h2,mul_add,←mul_assoc,h0,zero_mul,zero_add,mul_one]
  induction j with
  | zero => rw [pow_zero,mul_one]
  | succ j ih => rw [pow_succ,←mul_assoc,ih,h1]

theorem spj_transfer {t : ZMod W} {u : ℕ} (r : ℕ) (he : W=D*m) (hd : 0< D)
    (hc : D.Coprime m) (hu : 1≤ u) (hdu : D∣u-1) (ht : IsUnit t) :
    ∃ b : ZMod m, IsUnit b ∧ ‖revSum (SPOrbit W u r) t‖=‖revSum (SPOrbit m u r) b‖ := by
  obtain ⟨b,hb,c,h0,h1⟩ := spj_phase he hc ht
  refine ⟨b,hb,?_⟩
  have h2 : revSum (SPOrbit W u r) t =
      ZMod.stdAddChar c*revSum (SPOrbit m u r) b := by
    rw [revSum,revSum,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold SPOrbit
    have h3 := spj_lift he hd (b.val*u^i.val)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] at h3
    rw [h1,add_mul,spj_fixed h0 hu hdu,AddChar.map_add_eq_mul,mul_assoc (D:ZMod W),h3]
  rw [h2,norm_mul,cb_norm,one_mul]

end

theorem spj_column {W a n B : ℕ} [NeZero W] (hn : 0< n)
    (hc : Nat.Coprime 3 W) (ha : a.Coprime W) (h : RSEBias W a n B) :
    ∃ t : ZMod W, IsUnit t ∧ (n:ℝ)≤ B*‖revSum (SPOrbit W 3 n) t‖ := by
  let f := fun i : Fin n => (a:ZMod W)*3^i.val
  have he : RSESum W a n = ∑ i,revSum (SPOrbit W 3 n) (f i) := by
    unfold RSESum
    rw [Fintype.sum_prod_type]
    simp only [RSEWave,revSum,SPOrbit,f,pow_add,Nat.cast_ofNat,mul_assoc]
  have h3 : IsUnit (3:ZMod W) := by
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc
  by_contra! hh
  have h1 (i : Fin n) (_ : i∈univ) : (B:ℝ)*‖revSum (SPOrbit W 3 n) (f i)‖< n :=
    hh _ (((ZMod.isUnit_iff_coprime _ _).mpr ha).mul (h3.pow i.val))
  have h2 := sum_lt_sum_of_nonempty (show (univ:Finset (Fin n)).Nonempty from
    ⟨⟨0,hn⟩,mem_univ _⟩) h1
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sq] at h2
  unfold RSEBias at h
  rw [he] at h
  exact h2.not_ge (h.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)))

theorem spj_average (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖=1) {n B R d : ℕ}
    (ha : (n:ℝ)≤ B*‖∑ i : Fin n,z i.val‖) (hs : 4*B*d*R≤ n) :
    (n:ℝ)*R ≤ 2*B*‖∑ i : Fin n,∑ j : Fin R,z (i.val+d*j.val)‖ := by
  let S := ∑ i : Fin n,z i.val
  let F := fun j : Fin R => ∑ i : Fin n,z (i.val+d*j.val)
  have h1 : ‖(R:ℂ)*S - ∑ j,F j‖ ≤ (R:ℝ)*(2*d*R) := by
    have he : (R:ℂ)*S=∑ _j : Fin R,S := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [he,←sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    have h (j : Fin R) (_ : j∈univ) : ‖S-F j‖≤ (2:ℝ)*d*R := by
      apply le_trans (rse_window z hz (d*j.val) n)
      rw [Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by exact_mod_cast j.isLt.le) (by positivity)) (by positivity)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h
  have h2 := (norm_sub_norm_le ((R:ℂ)*S) (∑ j,F j)).trans h1
  rw [norm_mul,Complex.norm_natCast] at h2
  have hs0 : (4:ℝ)*B*d*R≤ n := by exact_mod_cast hs
  rw [sum_comm]
  change (n:ℝ)*R ≤ 2*B*‖∑ j,F j‖
  change (n:ℝ)≤ B*‖S‖ at ha
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤ B),
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ)≤ R),
    mul_le_mul_of_nonneg_left hs0 (by positivity : (0:ℝ)≤ R)]

theorem spj_row (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖=1) {n B R d : ℕ}
    (hn : 0< n) (ha : (n:ℝ)≤ B*‖∑ i : Fin n,z i.val‖) (hs : 4*B*d*R≤ n) :
    ∃ i : Fin n, (R:ℝ)≤2*B*‖∑ j : Fin R,z (i.val+d*j.val)‖ := by
  by_contra! h
  have h1 := sum_lt_sum_of_nonempty (show (univ:Finset (Fin n)).Nonempty from
    ⟨⟨0,hn⟩,mem_univ _⟩) (fun i _ => h i)
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  exact h1.not_ge ((spj_average z hz ha hs).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)))

theorem spj_packet {W D m d R n e a B : ℕ} [NeZero W] [NeZero m]
    (hsp : SPSplit W D m d R n e) (hr : 0< R) (hB : 2*B≤ R)
    (hc : Nat.Coprime 3 W) (ha : a.Coprime W) (hb : RSEBias W a n B) :
    ∃ b : ZMod m, IsUnit b ∧ (R:ℝ)≤ ((2*B:ℕ):ℝ)*‖revSum (SPOrbit m (3^d) R) b‖ := by
  have hd := hsp.stride
  have hn := lt_of_lt_of_le (by positivity : 0<2*R^2*d) hsp.room
  have hs : 4*B*d*R≤ n := by
    calc
      _ = 2*(2*B)*R*d := by ring
      _ ≤ 2*R*R*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))
      _ = 2*R^2*d := by ring
      _ ≤ _ := hsp.room
  have h3 : IsUnit (3:ZMod W) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc
  obtain ⟨t,ht,ht0⟩ := spj_column hn hc ha hb
  let z := fun i : ℕ => ZMod.stdAddChar (t*3^i)
  have ht1 : (n:ℝ)≤ B*‖∑ i : Fin n,z i.val‖ := by
    simpa only [z,revSum,SPOrbit,Nat.cast_ofNat] using ht0
  obtain ⟨i,hi⟩ := spj_row z (fun _ => cb_norm _) hn ht1 hs
  have h0 : ∑ j : Fin R,z (i.val+d*j.val)=revSum (SPOrbit W (3^d) R) (t*3^i.val) := by
    unfold z revSum SPOrbit
    simp only [pow_add,pow_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  obtain ⟨b,hbu,he⟩ := spj_transfer R hsp.eq hsp.small hsp.cop
    (Nat.one_le_pow d 3 (by decide)) hsp.ret (ht.mul (h3.pow i.val))
  rw [h0,he] at hi
  refine ⟨b,hbu,?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hi

open Finset

def SPTStart (C B : ℕ) := max (2*B) (SPLimit (4*SPSpan C) (2*B))

def SPTBound (C B : ℕ) := (SPTStart C B)^(2*SPSpan C)

theorem spt_contra {W D m d R n e a B : ℕ} [NeZero W]
    (hsp : SPSplit W D m d R n e) (hp : 0< B) (hB : 2*B≤ R)
    (hr : SPLimit e (2*B)≤ R)
    (hc : Nat.Coprime 3 W) (ha : a.Coprime W) (hb : RSEBias W a n B) : False := by
  have hR := lt_of_lt_of_le (by positivity : 0<2*B) hB
  have hm := hsp.large
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b,hbu,he⟩ := spj_packet hsp hR hB hc ha hb
  have hmw : m∣W := ⟨D,hsp.eq.trans (mul_comm _ _)⟩
  have hu : IsUnit ((3^d:ℕ):ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((hc.of_dvd_right hmw).pow_left d)
  exact he.not_gt (spa_cancel hm hu (by positivity) hr le_rfl hsp.upper hsp.ord hbu)

theorem spt_size {W C L a B : ℕ} [NeZero W] (hp : 0< B)
    (hl : W≤ L^(4*C)) (hc : Nat.Coprime 3 W) (ha : a.Coprime W)
    (h : ∀ D H : ℕ,0< D → D∣W → 0< H →
      (∀ p : ℕ,p.Prime → p∣D → orderOf (3:ZMod p)≤ H) →
      D.primeFactors.card≤ C ∧ D≤ H^(4*C))
    (hb : RSEBias W a (L/8) B) : W< SPTBound C B := by
  have hz : 2≤ SPTStart C B := (show 2≤2*B by omega).trans (le_max_left _ _)
  by_contra! hn
  obtain ⟨R,D,m,d,hR,hsp⟩ := spb_reduce hz hn hl hc h
  obtain ⟨h1,h2⟩ := max_le_iff.mp hR
  exact spt_contra hsp hp h1 h2 hc ha hb

def SPTCeiling (C : ℕ) := SPTBound C 46221064723759104

theorem spt_packet {J L C W a : ℕ} (h : RSIPacket J L C W a) :
    W< SPTCeiling C := by
  obtain ⟨_,hl,hc,ha,_,hs,hW,hb⟩ := h
  exact spt_size (by decide) hl hc ha hs hb

theorem spt_threshold (C : ℕ) : RSIThreshold C (SPTCeiling C) := by
  intro J L W a h
  exact h.1.trans (spt_packet h).le

def SPZCost (C : ℕ) := RSOMult C (SPTCeiling C)

def SPZCut (s : ℕ) := max ((64*s+6)^2) (16*SPZCost (2*s))

def SPZFull (u v L : ℕ) : Prop :=
  orderOf (3:ZMod (v-u))=L ∧ orderOf (3:ZMod (v+u))=L

def SPZDigit (u g L : ℕ) : Prop :=
  ∃ i : ℕ, 2≤ i ∧ i+1< L ∧ (g*u)^2/3^i%3=2 ∧ MirrorDigits i ((g*u)^2)

def SPZTests (u v q g L : ℕ) : Prop :=
  (∀ C B : ℕ,B∣q →
    (L/orderOf (3:ZMod B))^(C+1) ≤ SPZCost C*(2*(q/B))) ∧
  (∀ h V C B : ℕ,L=2*h → (V=3^h*(g*u)+g*v ∨ V+g*v=3^h*(g*u)) →
    B ∣ RSFDen (2*(g^2*q)) V →
    (L/orderOf (3:ZMod B))^(C+1) ≤ SPZCost C*(RSFDen (2*(g^2*q)) V/B))

def SPZRegion (u v g L : ℕ) : Prop :=
  SPZFull u v L ∨ (¬SPZFull u v L ∧ ∀ s : ℕ,SPZCut s≤ L → L^s< g)

theorem spz_uniform {F M L c B d N : ℕ} (h : RSISource F M L c) (C : ℕ)
    (hb : B∣F) (he : L=d*N) (hr : B∣3^d-1) :
    N^(C+1)≤ SPZCost C*(F/B) :=
  rsi_uniform h (spt_threshold C) hb he hr

theorem spz_relative {F M L c B : ℕ} (h : RSISource F M L c) (C : ℕ) (hb : B∣F) :
    (L/orderOf (3:ZMod B))^(C+1)≤ SPZCost C*(F/B) :=
  rsi_relative h (spt_threshold C) hb

theorem spz_absolute {F M L c : ℕ} (h : RSISource F M L c) (C : ℕ) :
    L^(C+1)≤ SPZCost C*F :=
  rsi_absolute h (spt_threshold C)

theorem spz_half {u v q g h d e : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=2*h)
    (hde : (d+u=v ∧ e=v+u) ∨ (d=v+u ∧ e+u=v)) (hd : d∣3^h-1) (C : ℕ) :
    (2*h)^(C+1)< SPZCost C*(16*g^2) :=
  rso_half hc hL hde hd (spt_threshold C)

theorem spz_poly {u v q g L s : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) (ht : SPZCut s≤ L) (hg : g≤ L^s) :
    SPZFull u v L :=
  rso_poly hc hL (spt_threshold (2*s)) (max_le_iff.mp ht).1 (max_le_iff.mp ht).2 hg

theorem spz_region {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) : SPZRegion u v g L := by
  by_cases hf : SPZFull u v L
  · exact .inl hf
  exact .inr ⟨hf,fun _ ht => lt_of_not_ge (fun hg => hf (spz_poly hc hL ht hg))⟩

theorem spz_tests {u v q g L : ℕ} (hc : CoverHit u v q g)
    (hL : orderOf (3:ZMod q)=L) : SPZTests u v q g L := by
  have h := rso_candidate hc hL
  exact ⟨fun C B hb => h.1 C _ B (spt_threshold C) hb,
    fun a V C B he hv hb => h.2.1 a V C _ he hv (spt_threshold C) B hb⟩

theorem spz_digit_iff {u v q g L : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=L) : SPZDigit u g L ↔ ¬CoverHit u v q g := by
  constructor
  · rintro ⟨i,_,hi,h2,_⟩ hc
    have hm := (mirror_root_digits hs hL.symm).mpr (by rw [←hL];exact hc.2)
    have ht := hm (i+1) hi.le
    rw [pow_succ 3 i] at ht
    have hh := Nat.mod_add_div ((g*u)^2%(3^i*3)) (3^i)
    rw [Nat.mod_mul_right_div_self,h2] at hh
    omega
  intro hn
  have hf : ¬MirrorDigits L ((g*u)^2) := by
    intro hd
    apply hn
    refine ⟨hs,?_⟩
    rw [hL]
    exact (mirror_root_digits hs hL.symm).mp hd
  obtain ⟨_,_,he,hg,_,hh,hpow⟩ := hs
  rw [hL] at hpow
  have ht : 2*(g*u)^2<3^L := by
    rw [hpow,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hh (by positivity : 0< g^2)]
  have h0 : 0< L := by
    by_contra! hn0
    rw [show L=0 by omega,pow_zero] at hpow
    have hq : 0< q := by omega
    have : 0<2*q*g^2 := by positivity
    omega
  have hy : 2*(g*v)^2+1=2*(g*u)^2+3^L := by rw [hpow,mul_pow,mul_pow,he];ring
  exact rsh_first ht (pow_dvd_pow_of_dvd (low_digits h0 hy).1 2) hf

theorem spz_escape {u v q g L : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=L) (hb : ¬(SPZTests u v q g L ∧ SPZRegion u v g L)) :
    SPZDigit u g L :=
  (spz_digit_iff hs hL).mpr (fun hc => hb ⟨spz_tests hc hL,spz_region hc hL⟩)

theorem spz_short {u v q g L s : ℕ} (hs : RootShape u v q g)
    (hL : orderOf (3:ZMod q)=L) (ht : SPZCut s≤ L) (hg : g≤ L^s) (hf : ¬SPZFull u v L) :
    SPZDigit u g L :=
  (spz_digit_iff hs hL).mpr (fun hc => hf (spz_poly hc hL ht hg))

theorem spz_reduction : OMA.R_oeis_a402459_R2.H1 ↔
    ∀ u v q g L : ℕ, RootShape u v q g → orderOf (3:ZMod q)=L →
      SPZTests u v q g L → SPZRegion u v g L → SPZDigit u g L := by
  rw [rso_reduction]
  constructor
  · intro h u v q g L hs hL _ _
    exact (spz_digit_iff hs hL).mpr (fun hc => h u v q g ⟨hc,rso_candidate hc rfl⟩)
  rintro h u v q g ⟨hc,_⟩
  exact (spz_digit_iff hc.1 rfl).mp
    (h u v q g _ hc.1 rfl (spz_tests hc rfl) (spz_region hc rfl)) hc

-- A first illegal digit is an actual internal digit of the original square.
example : SPZDigit 4611 1 16 := by
  refine ⟨6,by decide,by decide,by decide,?_⟩
  intro t ht
  rw [←Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 ht),show (1*4611)^2%3^6=36 by decide]
  by_cases h : 4≤t
  · have h1 := Nat.pow_le_pow_right (by decide : 0<3) h
    have h2 := Nat.mod_le 36 (3^t)
    norm_num at h1
    omega
  by_cases h3 : t=3
  · subst t;decide
  have hd : 3^t∣36 := dvd_trans (pow_dvd_pow 3 (by omega : t≤2)) (by decide)
  rw [Nat.mod_eq_zero_of_dvd hd,mul_zero]
  positivity
-- The precise failure of the lower half-circle bound uses the next prefix.
example : 2*((4611:ℕ)^2%3^6)<3^6 ∧ 3^7≤2*(4611^2%3^7) := by decide
example : 2*((4611:ℕ)^2%3^16)<3^16 := by decide
-- Seeing a legal last prefix does not recover every intermediate one.
example : ¬MirrorDigits 16 (4611^2) := fun h => (by decide :
    ¬2*((4611:ℕ)^2%3^7)<3^7) (h 7 (by decide))
-- A root shape cannot be declared a counterexample solely from the full periods.
example : (6541:ℕ)^2=4611^2+(3^16-1)/2 ∧ Nat.Coprime 4611 6541 := by decide
example : 1930∣3^16-1 ∧ ¬1930∣3^8-1 := by decide
example : 11152∣3^16-1 ∧ ¬11152∣3^8-1 := by decide
-- In the short branch every triggered fixed power is strictly exceeded.
example (u v g L s : ℕ) (h : SPZRegion u v g L) (hn : ¬SPZFull u v L)
    (ht : SPZCut s≤L) : L^s< g := (h.resolve_left hn).2 s ht

#print axioms spz_uniform
#print axioms spz_relative
#print axioms spz_absolute
#print axioms spz_half
#print axioms spz_poly
#print axioms spz_region
#print axioms spz_tests
#print axioms spz_digit_iff
#print axioms spz_escape
#print axioms spz_short
#print axioms spz_reduction
end OMA.R_oeis_a402459_R2_H1_R1
