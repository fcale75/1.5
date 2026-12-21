import ACSP.CyclicClasses
import ACSP.FiniteReadout

/-! # Extending the rational action on the discriminant group

For every possible linear permutation the condition on its action on
representatives cuts out a closed set. These sets are disjoint and
their union contains the dense subgroup of rational elements.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open RankOne Tate Sp Levels
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vectors_sub {d : Fin 2 → ℚ_[p]ˣ} {u v : Fin 2 → ℚ_[p]}
    (hu : u ∈ vectors d) (hv : v ∈ vectors d) : u-v ∈ vectors d := by
  rw [vectors_iff] at *
  intro j
  rw [Pi.sub_apply,sub_div]
  exact (PadicInt.subring p).sub_mem (hu j) (hv j)

variable {A X R : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace X] [Zero X] [Group R] (B : Block p A X)

local notation "M" => Vec Unit (ZMod p)
local notation "Q" => B.level (newDiag p)

def Block.fiber (h : M ≃ₗ[ZMod p] M) : Set (Q).toSubgroup :=
  ⋂ x : Vec Unit ℤ_[p], ⋂ y : Vec Unit ℤ_[p], ⋂ (_ : red y = h (red x)),
    {q | (B.τ q.val (representative x,0)).1 - representative y ∈ vectors (newDiag p)}

theorem Block.fiber_closed (h : M ≃ₗ[ZMod p] M) : IsClosed (B.fiber h) := by
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  apply (vectors_compact (newDiag p)).isClosed.preimage
    (f := fun q : (Q).toSubgroup => (B.τ q.val (representative x,0)).1 - representative y)
  exact (B.continuous.comp (continuous_subtype_val.prodMk
    (continuous_const (y := (representative x,(0 : X)))))).fst.sub continuous_const

theorem Block.fiber_mem (h : M ≃ₗ[ZMod p] M) (q : (Q).toSubgroup)
    (e : q ∈ B.fiber h) (x y : Vec Unit ℤ_[p]) (eq : red y = h (red x)) :
    (B.τ q.val (representative x,0)).1 - representative y ∈ vectors (newDiag p) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp e x) y) eq

theorem Block.unique (q : (Q).toSubgroup) (h k : M ≃ₗ[ZMod p] M)
    (eh : q ∈ B.fiber h) (ek : q ∈ B.fiber k) : h = k := by
  ext m
  obtain ⟨x,hx⟩ := onto m
  obtain ⟨y,hy⟩ := onto (h (red x))
  obtain ⟨z,hz⟩ := onto (k (red x))
  have e := vectors_sub (B.fiber_mem k q ek x z hz) (B.fiber_mem h q eh x y hy)
  rw [sub_sub_sub_cancel_left,same_class,hy,hz,hx] at e
  rw [e]

theorem Block.extend {δ : R →* A} (d : DenseRange δ)
    (f : lattice δ (Q) →* M ≃ₗ[ZMod p] M)
    (act : ∀ a x y, red y = f a (red x) →
      (B.τ (δ a.val) (representative x,0)).1 - representative y ∈ vectors (newDiag p)) :
    ∃ γ : (Q).toSubgroup →* M ≃ₗ[ZMod p] M, B.OnClasses γ ∧
      (∀ m, IsLocallyConstant (fun q => γ q m)) ∧
      ∀ a, γ (atLevel δ (Q).toSubgroup a) = f a := by
  let : Finite (M ≃ₗ[ZMod p] M) := Finite.of_injective (fun f => (f : M → M)) DFunLike.coe_injective
  obtain ⟨γ,lc,mem,eq⟩ := extend_finite (dense_atLevel d (Q).isOpen) f B.fiber
    B.fiber_closed B.unique (fun a => Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun y =>
      Set.mem_iInter.mpr fun e => act a x y e)
  refine ⟨γ,?_,fun m => lc.comp (fun g => g m),eq⟩
  intro q x
  obtain ⟨y,hy⟩ := onto (γ q (red x))
  exact ⟨y,hy,B.fiber_mem _ _ (mem q) _ _ hy⟩

end
end ACSP.Arithmetic.Dihedral.Cyclic
