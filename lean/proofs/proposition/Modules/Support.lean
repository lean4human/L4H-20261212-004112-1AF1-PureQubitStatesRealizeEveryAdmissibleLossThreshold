import Target

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

abbrev Bit := Fin 2

variable {X I K : Type} [Fintype X] [Fintype I] [Fintype K]

def mix (f : I → X → ℂ) (x y : X) := ∑ i, f i x * star (f i y)

theorem gram_span (M : Matrix X I ℂ) :
    Submodule.span ℂ (Set.range (M * Mᴴ).col) = Submodule.span ℂ (Set.range M.col) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
    rintro _ ⟨v, rfl⟩
    exact ⟨Mᴴ *ᵥ v, Matrix.mulVec_mulVec _ _ _⟩
  · rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols, rank_self_mul_conjTranspose]

theorem mix_span {f : I → X → ℂ} {g : K → X → ℂ} (h : ∀ x y, mix f x y = mix g x y) :
    Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range g) := by
  let A : Matrix X I ℂ := Matrix.of fun x i => f i x
  let B : Matrix X K ℂ := Matrix.of fun x i => g i x
  have he : A * Aᴴ = B * Bᴴ := by
    ext x y
    exact h x y
  change Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col)
  rw [← gram_span, ← gram_span B, he]

omit [Fintype X] [Fintype I] in
theorem expand {f : I → X → ℂ} {g : K → X → ℂ}
    (h : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range g)) :
    ∃ c : I → K → ℂ, ∀ i x, f i x = ∑ k, c i k * g k x := by
  have hm (i) : f i ∈ Submodule.span ℂ (Set.range g) := by
    rw [← h]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hm i)
  exact ⟨c, fun i x => by simpa [Finset.sum_apply] using congrFun (hc i).symm x⟩

theorem small_support {f : I → X → ℂ} {g : K → X → ℂ} (h : ∀ x y, mix f x y = mix g x y) :
    ∃ (B : Type) (_ : Fintype B) (a : B → K) (c : I → B → ℂ),
      Fintype.card B ≤ Fintype.card I ∧ ∀ i x, f i x = ∑ k, c i k * g (a k) x := by
  obtain ⟨B, a, ha, he, hl⟩ := exists_linearIndependent' ℂ g
  let _ := Fintype.ofInjective a ha
  have hs := (mix_span h).trans he.symm
  obtain ⟨c, hc⟩ := expand hs
  refine ⟨B, inferInstance, a, c, ?_, hc⟩
  rw [← finrank_span_eq_card hl, ← hs]
  exact finrank_range_le_card f


theorem positive_factor {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) : ∃ b : A, a = b * star b :=
  CStarAlgebra.nonneg_iff_eq_mul_star_self.mp ha

def root (ρ : DensityState Bit) (z x : Bit) : ℂ :=
  (positive_factor ρ.val ρ.property.1).choose x z

theorem root_eq (ρ : DensityState Bit) (x y : Bit) :
    ρ.val x y = ∑ z, root ρ z x * star (root ρ z y) := by
  exact congrArg (fun M : CStarMatrix Bit Bit ℂ => M x y)
    (positive_factor ρ.val ρ.property.1).choose_spec

def ket (u : Bit → ℂ) : CStarMatrix Bit Bit ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun x y => if y = 0 then u x else 0)

theorem pure_local (u : Bit → ℂ) (h : ∑ i, u i * star (u i) = 1) :
    ∃ ρ : DensityState Bit, ∀ x y, ρ.val x y = u x * star (u y) := by
  have he (x y) : (ket u * star (ket u)) x y = u x * star (u y) := by
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, ket]
  refine ⟨⟨_, mul_star_self_nonneg (ket u), ?_⟩, he⟩
  change ∑ i, (ket u * star (ket u)) i i = 1
  simp_rw [he]
  exact h

end
end Loss
