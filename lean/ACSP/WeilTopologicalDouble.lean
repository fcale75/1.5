import ACSP.WeilTopology

/-! The nonsplit central extension admits a group topology making
the projection continuous and open and the Weil action smooth.
The character need not have conductor the integers. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G]
set_option maxHeartbeats 1200000
variable [CharZero E] [ProperSpace P]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}

theorem WeilDouble.topology [CharP (ResidueField (Hecke.integers E)) 2] [Group.IsPerfect G]
    {ε : G} (d : WeilDouble lc p T ε) (i : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (sol : ∃ a b : O, a^2 + b^2 = -1)
    (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1) :
    ∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ Cover.DoubleCover p ε ∧
      ∀ y, IsLocallyConstant (fun g => T g y) := by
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
  let e : GroupSp I P ≃* GroupSp I P := change c⁻¹
  have cov (g : G) (v : Vec I P) (t : P) (y : V) :
      T g (S l v t y) = S l (act (e (p g)) v) t (T g y) := by
    have rel (x : P) : reduce (algebraMap (R) E) χ' (.ofAdd x) =
        reduce (algebraMap (R) E) χ (.ofAdd (c.val*x)) := rfl
    have eq : change c (e (p g)) = p g := (change c).apply_symm_apply _
    have a := change_act c (e (p g)) v
    rw [eq] at a
    rw [scale_operator (ψ) l c rel,scale_operator (ψ) l c rel,d.covariance,a]
  obtain ⟨τ,top,cp,opened,sm⟩ := D.cover_topology lc' nt' sol i p T e
    (continuous_change c⁻¹) cov d.onto ⟨ε,(d.kernel ε).mpr (Or.inr rfl),d.minus⟩
  exact ⟨τ,top,⟨cp,opened,d.onto,d.kernel,fun ⟨s,_,eq⟩ => d.nonsplit ⟨s,eq⟩⟩,sm⟩

end
end ACSP.Sp.Parameter
