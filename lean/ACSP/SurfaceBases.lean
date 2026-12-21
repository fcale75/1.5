import ACSP.AdelicSurface

/-!
# Changing the local bases in the adelic diagrams

Conjugate only the component at t. The two adelic characters are
transported in the opposite direction.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology
open scoped Matrix
noncomputable section
variable {I A T B R k : Type} [Group A] [TopologicalSpace A] [Group T] [TopologicalSpace T]
    [Group B] [Group R] [Field k] {t q : ℕ} [Fact t.Prime]
    {Γ : Subgroup B}
local notation "G" => GroupAt ℚ_[t] I

open Sp NumberField
variable [IsTopologicalGroup T] {d : R →* A} {f : R →* B} {δ : Γ →* T}
    {r r' : B →* GroupAt ℚ_[t] I} {a : GroupAt ℚ_[t] I}

omit [TopologicalSpace T] [IsTopologicalGroup T] in
theorem conj_pair (a x : G) (v : T) :
    MulAut.conj (1,a) (v,x) = (v,MulAut.conj a x) := by
  simp [MulAut.conj_apply]

def Square.change (S : Square d f δ r) (eq : ∀ b, r' b = MulAut.conj a (r b)) :
    Square d f δ r' where
  j := (MulAut.conj (1,a)).toMonoidHom.comp S.j
  closed := ((Homeomorph.mulLeft ((1,a) : T × G)).trans
    (Homeomorph.mulRight (1,a)⁻¹)).isClosedEmbedding.comp S.closed
  incl := S.incl
  comm y := by
    change MulAut.conj (1,a) (S.j (d y)) = _
    rw [S.comm,conj_pair,eq]

def AdelicCharacter.change {E : Type} [Field E] [NumberField E] {χ : B →* Eˣ}
    (ν : AdelicCharacter δ r χ) (eq : ∀ b, r' b = MulAut.conj a (r b)) :
    AdelicCharacter δ r' χ where
  map := ν.map.comp (MulAut.conj (1,a)).symm.toMonoidHom
  cont := ν.cont.comp ((continuous_const.mul continuous_id).mul continuous_const)
  rational x := by
    change ν.map ((MulAut.conj (1,a)).symm (δ x,r' x.val)) = _
    rw [eq,← conj_pair,MulEquiv.symm_apply_apply,ν.rational]

variable (Y : I → Mat ℚ_[t])

def basisChange : G := (1,fun i => (asUnit (Y i))⁻¹)

theorem basisChange_split (g : Split ℚ_[t] I) :
    MulAut.conj (basisChange Y) (splitCoordinates (fun _ => 1) g) = splitCoordinates Y g := by
  refine Prod.ext (by simp [basisChange,splitCoordinates]) (funext fun i => Units.ext ?_)
  have one : asUnit (1 : Mat ℚ_[t]) = 1 := asUnit_eq (1 : GL (Fin 3) ℚ_[t])
  change ((asUnit (Y i))⁻¹).val * (changeSL (asUnit (1 : Mat ℚ_[t]))⁻¹ (g i)).val *
    (((asUnit (Y i))⁻¹)⁻¹).val = _
  rw [one,inv_one]
  have h : changeSL 1 (g i) = g i := by
    apply Subtype.ext
    change (1 : GL (Fin 3) ℚ_[t]).val * (g i).val * _ = _
    simp
  rw [h]
  rfl

omit [IsTopologicalGroup T] in
theorem basisChange_rational {E : Type} [Field E] (σ : I → E →+* ℚ_[t])
    (C : I → GL (Fin 3) ℚ_[t]) (x : Pairs E) :
    atSplit σ (fun i => (asUnit (Y i))⁻¹ * C i) x =
      MulAut.conj (basisChange Y) (atSplit σ C x) := by
  refine Prod.ext (by simp [atSplit,basisChange]) (funext fun i => ?_)
  change MulAut.conj ((asUnit (Y i))⁻¹ * C i) _ = _
  rw [map_mul]
  rfl

theorem Square.SplitAt.change {w : Split ℚ_[t] I →* A}
    {S : Square d f δ r} (h : S.SplitAt w (fun _ => 1))
    (e : ∀ b, r' b = MulAut.conj (basisChange Y) (r b)) :
    (S.change e).SplitAt w Y where
  local_image g := by
    change MulAut.conj (1,basisChange Y) (S.j (w g)) = _
    rw [h.local_image,conj_pair,basisChange_split]
  away_kernel x hx := by
    apply h.away_kernel
    change (MulAut.conj (1,basisChange Y) (S.j x)).1 = 1 at hx
    simpa [MulAut.conj_apply] using hx

end
end ACSP.Picard.Sim

