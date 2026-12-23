import ACSP.OddTowerInner
import ACSP.OddTowerLocalRank
import ACSP.StandardSlice

/-! # The rank bound is independent of the local symplectic basis

The new basis need only preserve the alternating form up to a scalar.
The scalar can have any valuation. -/
namespace ACSP.Sp
open Parameter Matrix Frequency Shear
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]

structure BasisChange (I P : Type) [Fintype I] [DecidableEq I] [NontriviallyNormedField P] where
  T : Vec I P ≃ₗ[P] Vec I P
  s : Pˣ
  mult : ∀ x y, form (T x) (T y) = s.val * form x y

attribute [local instance] Sp.symplectic_topology
namespace BasisChange
variable (b : BasisChange I P)

def rotation : GroupSp I P :=
  let f := b.T.toLinearMap.comp (scale b.s⁻¹)
  ⟨_,Hermitian.RowModel.symplectic_of_preserves f (by
    intro x y
    change form (b.T (scale b.s⁻¹ x)) (b.T (scale b.s⁻¹ y)) = _
    rw [b.mult,multiplier,← mul_assoc,Units.mul_inv,one_mul])⟩

theorem decompose (x : Vec I P) : act b.rotation (scale b.s x) = b.T x := by
  have eq : act b.rotation (scale b.s x) =
      b.T (scale b.s⁻¹ (scale b.s x)) := LinearMap.toMatrix'_mulVec
        (b.T.toLinearMap.comp (scale b.s⁻¹)) _
  rw [eq,undo]

def conjugate : GroupSp I P ≃ₜ* GroupSp I P :=
  Depth.Tower.conjugateAfter b.rotation (similitude b.s)

theorem intertwines (g : GroupSp I P) (x : Vec I P) :
    b.T (act g x) = act (b.conjugate g) (b.T x) := by
  change _ = act (b.rotation * change b.s g * b.rotation⁻¹) _
  rw [← b.decompose x,act_mul,← act_mul b.rotation⁻¹ b.rotation,inv_mul_cancel,act_one,
    act_mul,change_act,b.decompose]

theorem shear (B : Matrix I I P) (h : B.IsSymm) :
    b.conjugate (upper (b.s.inv • B) (h.smul _)) =
      b.rotation * upper B h * b.rotation⁻¹ := by
  change b.rotation * change b.s _ * b.rotation⁻¹ = _
  rw [change_upper]
  have e : b.s.val • (b.s.inv • B) = B := by rw [smul_smul,Units.val_inv,one_smul]
  have a : upper (b.s.val • (b.s.inv • B)) ((h.smul _).smul _) = upper B h :=
    Subtype.ext (congrArg (fun D => fromBlocks 1 D 0 1) e)
  rw [a]

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} {add : ∀ x y, ψ (x+y) = ψ x * ψ y}
    {ρ : GroupSp I P →* V ≃ₗ[k] V}

theorem pull_frequency {M : Matrix I I P} {x : V}
    (occ : PlaneTest.frequency add (ρ.comp b.conjugate.toMulEquiv.toMonoidHom) M x) :
    PlaneTest.frequency add ρ (b.s.inv • M) (ρ b.rotation⁻¹ x) := by
  obtain ⟨f,nz,eq⟩ := (functional _ _ _).mp occ
  apply (functional _ _ _).mpr
  refine ⟨f.comp (ρ b.rotation).toLinearMap,?_,?_⟩
  · change f (ρ b.rotation (ρ b.rotation⁻¹ x)) ≠ 0
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact nz
  intro u y
  obtain ⟨B,hB,rfl⟩ := param u
  have a := eq (n _ (hB.smul b.s.inv)) (ρ b.rotation y)
  change f (ρ (b.conjugate (upper (b.s.inv • B) (hB.smul _))) (ρ b.rotation y)) =
    (ψ (trace (M * (b.s.inv • B))) : k) * f (ρ b.rotation y) at a
  rw [b.shear B hB,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,
    LinearEquiv.mul_apply,Matrix.mul_smul,← Matrix.smul_mul] at a
  exact a

theorem local_rank [CharZero P] (low : PlaneTest.LocalRank add ρ) :
    PlaneTest.LocalRank add (ρ.comp b.conjugate.toMulEquiv.toMonoidHom) := by
  refine ⟨fun x => (low.smooth x).comp_continuous b.conjugate.continuous,?_,?_⟩
  · intro x fix
    apply low.fixed x
    intro g
    obtain ⟨h,rfl⟩ := b.conjugate.surjective g
    exact fix h
  intro x M sym occ
  have bound := low.rank _ _ (sym.smul _) (b.pull_frequency occ)
  have ne : b.s.inv ≠ 0 := b.s⁻¹.ne_zero
  rwa [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ne)] at bound

end BasisChange
end
end ACSP.Sp
