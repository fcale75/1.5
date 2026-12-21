import ACSP.PeriodFiltration

/-! # Filtration zero with two consecutive weights

A column may have a simple pole, but its image modulo the first
filtration step must be integral. A projection onto that step
isolates the pole simultaneously for both columns. -/
namespace ACSP.TwoLines.Period
open Matrix
open scoped Matrix
noncomputable section
variable {L C : Type} [Field L] [CommRing C] [Algebra L C]
    {O : Subalgebra L C} {t : Cˣ} {p : GL (Fin 2) C}
    {F : Submodule L (Fin 2 → L)}

def filtrationZero (O : Subalgebra L C) (t : Cˣ)
    (F : Submodule L (Fin 2 → L)) (Z : Two C) : Prop :=
  integral O (t.val • Z) ∧ ∀ A : Two L, (∀ v ∈ F, A *ᵥ v = 0) →
    integral O (extend C A * Z)

theorem projection (F : Submodule L (Fin 2 → L)) :
    ∃ U : Two L, columns F U ∧ ∀ v ∈ F, (1 - U) *ᵥ v = 0 := by
  obtain ⟨r,hr⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  refine ⟨LinearMap.toMatrix' (F.subtype.comp r),?_,?_⟩
  · intro j
    simp only [LinearMap.toMatrix'_apply]
    exact (r (Pi.single j 1)).property
  rintro v hv
  rw [Matrix.sub_mulVec,one_mulVec,LinearMap.toMatrix'_mulVec,sub_eq_zero]
  exact (congrArg F.subtype (LinearMap.congr_fun hr (⟨v,hv⟩ : F))).symm

theorem filtrationZero.expansion {Z : Two C} (h : filtrationZero O t F Z) :
    ∃ (Q M : Two C) (U : Two L), integral O Q ∧ integral O M ∧ columns F U ∧
      Z = Q + (t⁻¹).val • (extend C U * M) := by
  obtain ⟨U,c,kill⟩ := projection F
  refine ⟨_,_,U,h.2 _ kill,h.1,c,?_⟩
  rw [Matrix.mul_smul,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul,
    map_sub,map_one,Matrix.sub_mul,one_mul,sub_add_cancel]

theorem filtrationZero.inverse (ht : t.val ∈ O)
    (cmp : ∀ Z, filtrationZero O t F Z ↔ integral O (p.inv * Z)) :
    integral O p.inv := by
  have h : filtrationZero O t F 1 := by
    have one : integral O (1 : Two C) := by
      simpa only [map_one] using integral.extend O (1 : Two L)
    exact ⟨integral.scale ht one,fun A _ => (integral.extend O A).mul one⟩
  simpa only [mul_one] using (cmp 1).mp h

theorem filtrationZero.step (cmp : ∀ Z, filtrationZero O t F Z ↔ integral O (p.inv * Z))
    (U : Two L) (u : columns F U) :
    integral O ((t⁻¹).val • (p.inv * extend C U)) := by
  rw [← Matrix.mul_smul,← cmp]
  constructor
  · rw [smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]
    exact integral.extend O U
  intro A kill
  have z : A * U = 0 := Matrix.ext fun i j => congrFun (kill _ (u j)) i
  rw [Matrix.mul_smul,← map_mul,z,map_zero,smul_zero]
  exact fun i j => O.zero_mem

theorem filtrationZero.adapted (ht : t.val ∈ O)
    (cmp : ∀ Z, filtrationZero O t F Z ↔ integral O (p.inv * Z)) :
    Adapted O t p F := by
  refine ⟨ht,inverse ht cmp,step cmp,expansion ?_⟩
  rw [cmp,p.inv_val]
  simpa only [map_one] using integral.extend O (1 : Two L)

end
end ACSP.TwoLines.Period
