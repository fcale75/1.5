import ACSP.WeilPerfectSign
import ACSP.ConductorScaling

/-! Produce a signed action for the original character by changing
symplectic coordinates after normalizing the conductor. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G] [Group.IsPerfect G]
set_option maxHeartbeats 1200000
variable [CharZero E] [CharP (ResidueField (Hecke.integers E)) 2]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc

theorem signed_character [ProperSpace P] (i : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (sol : ∃ a b : O, a^2 + b^2 = -1)
    (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1) :
    ∃ (G : Type) (_ : Group G) (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V)),
      Group.IsPerfect G ∧ SignedAction lc p T := by
  have nz : ∃ t, reduce (algebraMap (R) E) χ (.ofAdd t) ≠ 1 := by
    obtain ⟨t,h⟩ := nt
    refine ⟨t,fun e => h ?_⟩
    have u : χ (.ofAdd t) = 1 := Units.ext (Subtype.ext (congrArg Units.val e))
    rw [reduce,MonoidHom.comp_apply,u,map_one]
  obtain ⟨c,sd⟩ := conductor_scale ball (ψ) nz
  let χ' : Multiplicative P →* (R)ˣ := {
    toFun := fun a => χ (.ofAdd (c.val*a.toAdd))
    map_one' := by simp
    map_mul' := by simp [mul_add] }
  have lc' : IsLocallyConstant (fun t : P => χ' (.ofAdd t)) :=
    lc.comp_continuous (continuous_const.mul continuous_id)
  have nt' : ∃ x, reduce (residue (R)) χ' (.ofAdd x) ≠ 1 := by
    obtain ⟨x,h⟩ := nt
    refine ⟨c.inv*x,?_⟩
    change reduce (residue (R)) χ (.ofAdd (c.val*(c.inv*x))) ≠ 1
    rwa [← mul_assoc,c.val_inv,one_mul]
  have A : Integral O := ⟨fun x => (ball x).mp,op⟩
  obtain ⟨f,hf⟩ := A.exists_ball E I
  let l := reduce_lc (algebraMap (R) E) lc'
  have D : Datum O l f := ⟨A.nontrivial sd,sd,half,hf⟩
  obtain ⟨H,inst,q,T,perf,actT⟩ := D.signed_cover lc' nt' i sol
  let e : GroupSp I P ≃* GroupSp I P := change c⁻¹
  let p := e.symm.toMonoidHom.comp q
  have eq (g : H) : change c⁻¹ (p g) = q g := e.apply_symm_apply _
  refine ⟨H,inst,p,T,perf,e.symm.surjective.comp actT.onto,?_,?_⟩
  · intro g hg
    apply actT.sign
    rw [← eq,hg,map_one]
  intro g v t y
  have rel (x : P) : reduce (algebraMap (R) E) χ (.ofAdd x) =
      reduce (algebraMap (R) E) χ' (.ofAdd ((c⁻¹).val*x)) := by
    change _ = reduce (algebraMap (R) E) χ (.ofAdd (c.val*(c.inv*x)))
    rw [← mul_assoc,c.val_inv,one_mul]
  rw [scale_operator l (ψ) c⁻¹ rel,scale_operator l (ψ) c⁻¹ rel,actT.covariance,
    ← eq,change_act]

end
end ACSP.Sp.Parameter
