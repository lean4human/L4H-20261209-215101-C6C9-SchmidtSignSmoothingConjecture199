-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing

open scoped BigOperators

private noncomputable def schmidtCast (f : ArithmeticFunction ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n => (f n : ℝ), by simp⟩

private theorem schmidtCast_apply (f : ArithmeticFunction ℤ) (n : ℕ) :
    schmidtCast f n = (f n : ℝ) := rfl

private theorem schmidtCast_one : schmidtCast 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [schmidtCast_apply, hn]

private theorem schmidtCast_mul (f g : ArithmeticFunction ℤ) :
    schmidtCast (f * g) = schmidtCast f * schmidtCast g := by
  ext n
  simp only [schmidtCast_apply, ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul]

private theorem schmidt_kernel1 (n : ℕ) :
    L4HSchmidtSignSmoothing.p1 n =
      D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.p1 n := rfl

private theorem schmidt_kernel2 (n : ℕ) :
    L4HSchmidtSignSmoothing.p2 n =
      D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.p2 n := rfl

private theorem schmidtCast_s1 (g : ArithmeticFunction ℤ) (n : ℕ) :
    L4HSchmidtSignSmoothing.s1 (schmidtCast g) n =
      (D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.s1 g n : ℝ) := by
  simp only [L4HSchmidtSignSmoothing.s1, D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.s1,
    schmidt_kernel1, schmidtCast_apply, Int.cast_sum, Int.cast_mul]

private theorem schmidtCast_s2 (g : ArithmeticFunction ℤ) (n : ℕ) :
    L4HSchmidtSignSmoothing.s2 (schmidtCast g) n =
      (D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.s2 g n : ℝ) := by
  simp only [L4HSchmidtSignSmoothing.s2, D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.s2,
    schmidt_kernel2, schmidtCast_apply, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_sum]

private theorem schmidt_unbounded_of_both_signs {T : ℕ → ℝ} {S : ℕ → ℤ}
    (hcast : ∀ n, T n = (S n : ℝ))
    (h : D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.BothSigns S) :
    ¬ BddAbove (L4HSchmidtSignSmoothing.badCutoffs T) := by
  rintro ⟨b, hb⟩
  obtain ⟨⟨p, hp, hp_pos⟩, ⟨q, hq, hq_neg⟩⟩ := h (b + 1)
  have hpos : 0 < T p := by
    rw [hcast]
    exact_mod_cast hp_pos
  have hneg : T q < 0 := by
    rw [hcast]
    exact_mod_cast hq_neg
  have hbad : b + 1 ∈ L4HSchmidtSignSmoothing.badCutoffs T := by
    refine ⟨Nat.succ_pos b, ?_⟩
    rintro ⟨c, hc⟩
    have hpc := hc p hp.le
    have hqc := hc q hq.le
    simp [L4HSchmidtSignSmoothing.sign, hpos] at hpc
    simp [L4HSchmidtSignSmoothing.sign, not_lt_of_ge hneg.le, hneg] at hqc
    omega
  exact Nat.not_succ_le_self b (hb hbad)

private theorem schmidt_cast_witness {f g : ArithmeticFunction ℤ}
    (h : D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.SourceCounterexample f g) :
    L4HSchmidtSignSmoothing.Nonconstant (schmidtCast f) ∧
    schmidtCast f * schmidtCast g = 1 ∧ schmidtCast g * schmidtCast f = 1 ∧
    (¬ BddAbove (L4HSchmidtSignSmoothing.badCutoffs (L4HSchmidtSignSmoothing.s1 (schmidtCast g)))) ∧
    (¬ BddAbove (L4HSchmidtSignSmoothing.badCutoffs (L4HSchmidtSignSmoothing.s2 (schmidtCast g)))) := by
  rcases h with ⟨_, _, _, ⟨n, hn, hne⟩, _, _, hfg, hgf, hs1, hs2, _, _⟩
  refine ⟨⟨n, Nat.succ_le_of_lt hn, ?_⟩, ?_, ?_,
    schmidt_unbounded_of_both_signs (schmidtCast_s1 g) hs1,
    schmidt_unbounded_of_both_signs (schmidtCast_s2 g) hs2⟩
  · change (f n : ℝ) ≠ (f 1 : ℝ)
    exact_mod_cast hne
  · rw [← schmidtCast_mul, hfg, schmidtCast_one]
  · rw [← schmidtCast_mul, hgf, schmidtCast_one]

private theorem schmidt_regimes_fail :
    (¬ L4HSchmidtSignSmoothing.ConstantSignClaims) ∧
      ¬ L4HSchmidtSignSmoothing.MixedSignClaims := by
  obtain ⟨⟨fp, gp, hp, hpos⟩, ⟨fm, gm, hm, htwo⟩⟩ :=
    D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.conjecture_1_99_counterexamples
  obtain ⟨hp_nc, hp_fg, hp_gf, hp1, _⟩ := schmidt_cast_witness hp
  obtain ⟨hm_nc, hm_fg, hm_gf, _, hm2⟩ := schmidt_cast_witness hm
  have hp_sign : L4HSchmidtSignSmoothing.ConstantSign (schmidtCast fp) := by
    intro n hn
    have hnpos : 0 < schmidtCast fp n := by
      rw [schmidtCast_apply]
      exact_mod_cast hpos n hn
    have honepos : 0 < schmidtCast fp 1 := by
      rw [schmidtCast_apply]
      exact_mod_cast hpos 1 Nat.zero_lt_one
    simp [L4HSchmidtSignSmoothing.sign, hnpos, honepos]
  have hmone : fm 1 = 1 := hm.1
  have hm_sign : L4HSchmidtSignSmoothing.MixedSign (schmidtCast fm) := by
    refine ⟨⟨1, le_rfl, ?_⟩, ⟨2, by decide, ?_⟩⟩
    · rw [schmidtCast_apply, hmone]
      norm_num
    · rw [schmidtCast_apply, htwo]
      norm_num
  refine ⟨?_, ?_⟩
  · intro h
    exact hp1 (h (schmidtCast fp) (schmidtCast gp) hp_nc hp_fg hp_gf hp_sign).1.1
  · intro h
    exact hm2 (h (schmidtCast fm) (schmidtCast gm) hm_nc hm_fg hm_gf hm_sign).2.1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact schmidt_regimes_fail.1 h.1
