import ACSP.ThetaCharacterObstruction
import ACSP.PlaneRestriction

/-! # The determinant test on the first hyperplane -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ}
namespace Plane
variable (p : Plane A s u)

def lineCharacter : A.Δ →* kˣ :=
  MonoidHom.mk' (fun x => Units.mk0 _ (p.coeff_ne x))
    (fun x y => Units.ext (congrArg Prod.fst (p.product_column x y)))

theorem on_generator (x : A.Δ) :
    A.classes x (D.π p.w) = (p.lineCharacter x).val • D.π p.w := p.character x

theorem line_moves (x : A.Δ) (ne : p.lineCharacter x ≠ 1) : A.classes x ≠ 1 := by
  intro h
  apply ne
  apply Units.ext
  apply (smul_left_inj p.nonzero).mp
  rw [← p.on_generator,h,Units.val_one,one_smul]
  rfl

variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : Γ →* G} {U : OpenSubgroup G} (i : lattice δ U →* A.Δ) (S : Subgroup Γ)

def onSubgroup : lattice (Arithmetic.diagonal δ S) (sublevel δ S U) →* A.Δ :=
  i.comp (MonoidHom.mk' (fun x => (⟨x.val.val,x.property⟩ : lattice δ U)) (fun _ _ => rfl))

def ThetaTest : Prop :=
  ∃ (l : ℕ) (_ : Fact l.Prime) (_ : 3 < l)
    (Q : OpenSubgroup (adelic δ S))
    (t : CommonTorus l (sublevel δ S U) Q)
    (V M' J : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : AddCommGroup M')
    (_ : Fintype J) (_ : Nonempty J) (q : Translates l k V M' J),
    Nonempty (Pullback (Arithmetic.diagonal δ S) (p.lineCharacter.comp (onSubgroup i S)) t q)

theorem persistence [NeZero (2 : k)] (data : p.ThetaTest i S)
    (B : Set G) (op : IsOpen B) (one : 1 ∈ B) :
    ∃ z : lattice δ U, z.val ∈ S ∧ δ z.val ∈ B ∧ A.classes (i z) ≠ 1 := by
  obtain ⟨l,hp,large,Q,t,V,M',J,_,_,_,_,_,q,⟨test⟩⟩ := data
  obtain ⟨x,close,move⟩ := test.noncongruence large (diagonal_dense δ S)
    _ (op.preimage continuous_subtype_val) one
  exact ⟨⟨x.val.val,x.property⟩,x.val.property,close,p.line_moves _ move⟩

end Plane
end
end ACSP.Arithmetic.Dihedral
