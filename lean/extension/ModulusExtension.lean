import DyadicPacking

noncomputable section
namespace Packing

/-- A simultaneous extension for all the affine upper bounds. -/
theorem extend_modulus {E : Set ℝ} (hne : E.Nonempty) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) {L : ℕ → ℝ} (hl : Monotone L) (hp : ∀ n, 0 < L n)
    (h : ∀ x ∈ E, ∀ y ∈ E, ∀ n : ℕ, f x - f y ≤ 1 / 2^n + L n * |x-y|) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Set.EqOn F f E ∧
      ∀ x y : ℝ, ∀ n : ℕ, |F x - F y| ≤ 1 / 2^n + L n * |x-y| := by
  have : Nonempty E := hne.to_subtype
  let cost := fun (x : ℝ) (p : E × ℕ) =>
    f p.1 + (1 / 2^p.2 + L p.2 * |x-p.1|)
  let F := fun x => ⨅ p, cost x p
  have hF (x : ℝ) (p : E × ℕ) : F x ≤ cost x p := by
    apply ciInf_le
    exact ⟨0, Set.forall_mem_range.mpr fun q => add_nonneg (hf _)
      (add_nonneg (by positivity) (mul_nonneg (hp _).le (abs_nonneg _)))⟩
  have hs (x y : ℝ) (n : ℕ) : F x - F y ≤ 1 / 2^n + L n * |x-y| := by
    rw [sub_le_comm]
    apply le_ciInf
    rintro ⟨z,m⟩
    have ht := abs_sub_le x y (z:ℝ)
    rcases le_total m n with hmn|hmn
    · have hu := hF x (z,m)
      simp only [cost] at hu ⊢
      linarith only [hu, mul_le_mul_of_nonneg_left ht (hp m).le,
        mul_le_mul_of_nonneg_right (hl hmn) (abs_nonneg (x-y)),
        show (0:ℝ) ≤ 1/2^n by positivity]
    · have hu := hF x (z,n)
      simp only [cost] at hu ⊢
      linarith only [hu, mul_le_mul_of_nonneg_left ht (hp n).le,
        mul_le_mul_of_nonneg_right (hl hmn) (abs_nonneg (y-z)),
        show (0:ℝ) ≤ 1/2^m by positivity]
  have ha (x y : ℝ) (n : ℕ) : |F x - F y| ≤ 1 / 2^n + L n * |x-y| := by
    have ht := hs y x n
    rw [abs_sub_comm y] at ht
    exact abs_le.mpr ⟨by linarith only [ht], hs x y n⟩
  refine ⟨F, ?_, ?_, ha⟩
  · apply Metric.continuous_iff.mpr
    intro x ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1:ℝ)/2 < 1)
    rw [div_pow, one_pow] at hn
    refine ⟨ε/2/L n, div_pos (half_pos hε) (hp _), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    exact (ha y x n).trans_lt (by linarith only [hn, (lt_div_iff₀ (hp n)).mp hy])
  · intro x hx
    apply le_antisymm
    · by_contra! he
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he) (by norm_num : (1:ℝ)/2 < 1)
      rw [div_pow, one_pow] at hn
      have hu := hF x (⟨x,hx⟩,n)
      simp [cost] at hu
      rw [one_div] at hn
      linarith
    · apply le_ciInf
      rintro ⟨z,n⟩
      exact (sub_le_iff_le_add'.mp (h x hx z z.property n))

end Packing
