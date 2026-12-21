import ACSP.PlanePlace
import ACSP.PrincipalAxis
import ACSP.PlaneGeometry

/-!
# The axis in the adelic factors

At a split place use the same coordinates for the rational group
and for the local norm-one group. At an odd division place use
the original norm-one group. The two inclusions in the finite
adelic group determine their commutation relations.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp
noncomputable section

variable {F D K A G T : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}

/-- Local data at an odd ramified place. -/
structure Ramified (B : QuaternionModel F D) (K A : Type) [Field K]
    [NormedDivisionRing A] [StarRing A] [Algebra K A] where
  p : ℕ
  prime : p.Prime
  odd : Odd p
  decay : ‖(p:A)‖ < 1
  σ : F →+* K
  model : QuaternionModel K A
  fst : model.a = σ B.a
  snd : model.b = σ B.b

variable (r : Ramified B K A)
abbrev Ramified.group (d : Fin 3 → Fˣ) := (r.model.hermitian (localDiagonal d r.σ)).group
abbrev Ramified.line (d : Fin 3 → Fˣ) := r.model.axis (localDiagonal d r.σ) 2

variable [NumberField F] {t : ℕ} [Fact t.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]}

structure PlaneFactors (r : Ramified B K A) (d : Fin 3 → Fˣ)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (G T : Type)
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T] where
  split : (F →ₐ[ℚ] ℚ_[t]) → Factor (GroupSp (Fin 3) ℚ_[t]) G
  div : Factor (r.group d) G
  disjoint : ∀ i j, i ≠ j → ∀ x, (split i).proj ((split j).incl x) = 1
  sd : ∀ i x, (split i).proj (div.incl x) = 1
  ds : ∀ i x, div.proj ((split i).incl x) = 1
  cont : ∀ i, Continuous (split i).incl
  part : ∀ i, Continuous (split i).part
  partR : Continuous div.part
  τ : T →* G
  inj : Function.Injective τ
  ct : Continuous τ
  isplit : ∀ i, unitary (B.Local (v i).σ) →* T
  idiv : unitary A →* T
  cr : Continuous idiv
  eqR : ∀ u, div.incl (r.line d u) = τ (idiv u)
  eqS : ∀ i u, (split i).incl (((v i).iso d).symm
    ((B.localModel (v i).σ).axis (localDiagonal d (v i).σ) 2 u)) = τ (isplit i u)

namespace PlaneFactors
variable {r} (f : PlaneFactors r d v G T)

def J : Factors ℚ_[t] G (F →ₐ[ℚ] ℚ_[t]) where
  j i := (f.split i).incl
  inj i := (f.split i).injective
  apart i j h a b := (f.split i).apart a _ (f.disjoint i j h b)
  split i g := by
    let l := f.split i
    refine ⟨g * (l.incl (l.proj g))⁻¹,l.proj g,inv_mul_cancel_right _ _ |>.symm,fun h => ?_⟩
    apply Commute.symm
    apply l.apart
    rw [map_mul,map_inv,l.left,mul_inv_cancel]

def i (j : F →ₐ[ℚ] ℚ_[t]) : SpecialLinearGroup (Fin 2) ℚ_[t] →* T :=
  (f.isplit j).comp ((v j).line d).symm.toMonoidHom

theorem first (j : F →ₐ[ℚ] ℚ_[t]) (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    f.J.j j ((v j).axisSL d g) = f.τ (f.i j g) := by
  have e := f.eqS j (((v j).line d).symm g)
  rw [← Place.axis_eq,MulEquiv.symm_apply_apply] at e
  exact e

theorem comm (u : unitary A) (j : F →ₐ[ℚ] ℚ_[t]) (g : GroupSp (Fin 3) ℚ_[t]) :
    Commute (f.J.j j g) (f.τ (f.idiv u)) := by
  rw [← f.eqR]
  exact (f.split j).apart g _ (f.sd j _)

theorem apart (u : unitary A) (j : F →ₐ[ℚ] ℚ_[t]) (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    f.idiv u * f.i j g = f.i j g * f.idiv u := by
  apply f.inj
  rw [map_mul,map_mul,← f.first]
  exact (f.comm u j _).symm.eq

theorem choose_unit [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A] :
    ∃ u : unitary A, Principal (f.idiv u) ∧ r.line d u ∉ Subgroup.center (r.group d) :=
  principal_axis r.model (localDiagonal d r.σ) f.idiv (i := 2) (l := 0) (by decide)
    f.cr r.odd r.decay

end PlaneFactors
end
end ACSP.OddDivision
