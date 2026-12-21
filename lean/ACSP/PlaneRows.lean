import ACSP.RightMatrix
import ACSP.CayleyPlanes

/-!
# Placing the distinguished coefficient first

Restriction uses row isometries for the diagonal (d,1,1). The
embedding into the Albert group uses columns for (1,1,d).
-/
namespace ACSP.Cayley
open Topology Detection
open scoped commutatorElement
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A]
    {I : Type} {F F' B L R : I → Type}
    [∀ i, Group (F i)] [∀ i, Group (F' i)] [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {ρ : Γ →* A} {q : ∀ i, F i →* B i}
    {φ : ∀ i, F i →* Γ} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (L i) (B i)} {v : Factor G A} {s : Γ} {T : A}
    {D : Action K E J G}

def Planes.reparam (Y : Planes D (MonoidHom.id Γ) ρ q φ η l v s T R)
    (e : ∀ i, F' i ≃* F i) :
    Planes D (MonoidHom.id Γ) ρ (fun i => (q i).comp (e i).toMonoidHom)
      (fun i => (φ i).comp (e i).toMonoidHom) η l v s T R where
  X := Y.X
  sq := Y.sq
  inv := Y.inv
  base := Y.base
  proj := Y.proj
  incl := Y.incl
  Q := Y.Q
  localMap := Y.localMap
  factor := Y.factor
  axis := Y.axis
  image := Y.image
  fixed := Y.fixed
  conjugate := Y.conjugate
  torus := Y.torus
  points := by
    obtain ⟨U,op,acc,pts⟩ := Y.points
    refine ⟨U,op,acc,?_⟩
    intro g hg
    obtain ⟨i,a,h,k⟩ := pts g hg
    refine ⟨i,(e i).symm a,?_⟩
    simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply] using
      And.intro h k

end
end ACSP.Cayley

namespace ACSP.Cayley.Double
open Hermitian
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : Fˣ)

def reverseRows (D : Type) [DivisionRing D] : Col D ≃ₗ[D] Col D where
  toFun x := ![x 2,x 1,x 0]
  invFun x := ![x 2,x 1,x 0]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def rowWeights (d : Fˣ) : Fin 3 → Fˣ := ![d,1,1]

theorem reverse_form (x y : Col D) :
    (B.hermitian (weights d)).h (reverseRows D x) (reverseRows D y) =
      (B.hermitian (rowWeights d)).h x y := by
  simp [QuaternionModel.hermitian,Fin.sum_univ_three,weights,rowWeights,reverseRows]
  abel

def columnEquiv :
    (B.hermitian (rowWeights d)).group ≃* isometries (gram (D := D) (d:F)) :=
  (Form.groupEquiv (reverseRows D) (reverse_form B d)).trans (rowEquiv B d).symm

theorem columnEquiv_apply (g : (B.hermitian (rowWeights d)).group) (x : Col D) :
    rowAction (columnEquiv B d g).val (reverseRows D x) = reverseRows D (g.val x) := by
  have h : rowEquiv B d (columnEquiv B d g) = Form.groupEquiv (reverseRows D) (reverse_form B d) g :=
    (rowEquiv B d).apply_symm_apply _
  change (rowEquiv B d (columnEquiv B d g)).val (reverseRows D x) = _
  rw [h]
  change reverseRows D (g.val ((reverseRows D).symm (reverseRows D x))) = _
  rw [LinearEquiv.symm_apply_apply]

end
end ACSP.Cayley.Double
