import ACSP.InertiaReciprocity
import ACSP.NormLocalCharacter

/-! # The narrow ray quotient with prescribed local square classes -/
namespace ACSP.FiniteIdeles
open Filter Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ

def positiveElements (F : Type) [Field F] : Subgroup Fˣ where
  carrier := {x | ∀ σ : F →+* ℝ, 0 < σ x.val}
  one_mem' := fun σ => by simp
  mul_mem' := fun {x y} hx hy σ => by rw [Units.val_mul,map_mul]; exact mul_pos (hx σ) (hy σ)
  inv_mem' := fun {x} hx σ => by rw [Units.val_inv_eq_inv_val,map_inv₀]; exact inv_pos.mpr (hx σ)

def squareRay (S : Set Pl) : Subgroup Ad :=
  (positiveElements F).map (data F).δ ⊔ testGroup S

variable {S : Set (HeightOneSpectrum (𝓞 F))}

theorem squareRay.positive (x : Fˣ) (h : ∀ σ : F →+* ℝ, 0 < σ x.val) :
    QuotientGroup.mk' (squareRay S) ((data F).δ x) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact (show (positiveElements F).map (data F).δ ≤ squareRay S from le_sup_left) ⟨x,h,rfl⟩

theorem squareRay.open_group (fin : S.Finite) : IsOpen (squareRay S : Set Ad) :=
  (squareRay S).isOpen_of_mem_nhds (g := 1) (mem_of_superset
    ((test_open fin).mem_nhds (testGroup S).one_mem) (show testGroup S ≤ squareRay S from le_sup_right))

theorem squareRay.quotient (fin : S.Finite) :
    (Set.range (QuotientGroup.mk' (squareRay S))).Finite ∧
    IsLocallyConstant (QuotientGroup.mk' (squareRay S)) := by
  let χ := QuotientGroup.mk' (squareRay S)
  have : DiscreteTopology (Ad ⧸ squareRay S) := QuotientGroup.discreteTopology (open_group fin)
  have ct : Continuous χ := QuotientGroup.continuous_mk
  obtain ⟨K,cp,h⟩ := classes (G := squareRay S) (fun x hx =>
    (QuotientGroup.eq_one_iff _).mp (positive x hx))
  refine ⟨(cp.image ct).finite_of_discrete.subset ?_,
    (IsLocallyConstant.of_discrete id).comp_continuous ct⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha,y,hy,rfl⟩ := h x
  have one : χ a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
  exact ⟨y,hy,by change χ y = χ (a*y); rw [map_mul,one]; exact (one_mul (χ y)).symm⟩

end
end ACSP.FiniteIdeles

