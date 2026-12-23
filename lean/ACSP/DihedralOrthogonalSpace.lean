import ACSP.DihedralChangeAxis

/-! # Orthogonal complements of positive subspaces -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

variable (H) (L : Submodule E V)

def orthogonal : Submodule E V where
  carrier := {x | Perp H L x}
  zero_mem' y _ := zero_left _ _
  add_mem' := by
    intro x y hx hy z hz
    rw [H.add,hx z hz,hy z hz,zero_add]
  smul_mem' := by
    intro q x hx z hz
    rw [H.mul,hx z hz,mul_zero]

def onSpace : Form E L where
  h x y := H.h x.val y.val
  add x y z := H.add x.val y.val z.val
  mul q x y := H.mul q x.val y.val
  symm x y := H.symm x.val y.val

variable {H L} {J : Submodule E V}

theorem perp_sum {x : V} : Perp H (L ⊔ J) x ↔ Perp H L x ∧ Perp H J x := by
  refine ⟨fun p => ⟨fun y h => p _ (Submodule.mem_sup_left h),
    fun y h => p _ (Submodule.mem_sup_right h)⟩,?_⟩
  rintro ⟨p,q⟩ z hz
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hz
  rw [H.add_right,p s hs,q t ht,zero_add]

theorem PositiveOn.complement [FiniteDimensional E V] (h : PositiveOn H σ L) :
    IsCompl L (orthogonal H L) := by
  refine ⟨Submodule.disjoint_def.mpr (fun x hx p => h.anisotropic x hx (p x hx)),?_⟩
  apply codisjoint_iff.mpr
  refine top_unique ?_
  intro x _
  obtain ⟨y,hy,perp⟩ := project H L h.anisotropic x
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,perp,add_sub_cancel _ _⟩

theorem onSpace_signature (sig : Signature H σ u a) (mem : u ∈ L) :
    Signature (onSpace H L) σ ⟨u,mem⟩ a := by
  refine ⟨sig.1,sig.2.1,?_,?_⟩
  · intro x nx
    exact sig.2.2.1 x.val (fun e => nx (Subtype.ext e))
  intro τ ne x nx
  exact sig.2.2.2 τ ne x.val (fun e => nx (Subtype.ext e))

end
end ACSP.Hermitian.Trace
