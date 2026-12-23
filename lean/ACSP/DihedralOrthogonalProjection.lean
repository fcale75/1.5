import ACSP.DihedralTraceDimension

/-! # Orthogonal projection onto an anisotropic subspace over a division ring -/
namespace ACSP.Hermitian.Trace
open Module Isotropic QuaternionModel
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (H : Form E V) (L : Submodule E V)

def Perp (x : V) : Prop := ∀ y ∈ L, H.h x y = 0

theorem perp_basis {I : Type} (b : Basis I E L) (x : V)
    (h : ∀ i, H.h x (b i).val = 0) : Perp H L x := by
  have z : (H.pairing x).comp L.subtype = 0 := by
    apply b.ext
    intro i
    change H.h (b i).val x = 0
    rw [H.symm,h,star_zero]
  intro y hy
  have e : H.h y x = 0 := DFunLike.congr_fun z (⟨y,hy⟩ : L)
  rw [H.symm,e,star_zero]

theorem project [FiniteDimensional E V]
    (an : ∀ x ∈ L, H.h x x = 0 → x = 0) (x : V) :
    ∃ y ∈ L, Perp H L (x-y) := by
  let I := Fin (finrank E L)
  let b := finBasis E L
  let r := LinearMap.pi (fun i : I => H.pairing (b i).val)
  let f := r.comp L.subtype
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have p := perp_basis H L b y.val (fun i => congrFun hy i)
    exact Subtype.ext (an _ y.property (p _ y.property))
  have dim : finrank E L = finrank E (I → E) := by
    rw [finrank_pi,Fintype.card_fin]
  obtain ⟨y,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f) dim).mp inj (r x)
  refine ⟨y.val,y.property,perp_basis H L b _ ?_⟩
  intro i
  rw [H.sub_left,sub_eq_zero]
  exact (congrFun e i).symm

end
end ACSP.Hermitian.Trace
