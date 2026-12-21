import ACSP.CentralLayer
import ACSP.OddRootLift
import ACSP.TraceBasis

/-!
# The full principal character in characteristic zero

Triviality on scalars and odd residue characteristic determine the
action of every residue matrix from its trace-free part. The trace
matrix on the full layer is therefore the original matrix M.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision
noncomputable section
variable {A T k K : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] [NormedField K] [IsUltrametricDist K]
    {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {v : OddPlace T k Δ} {m : ℕ} (L : Layer e U v m)

def Layer.HasCharacter (w : Classes Γ U → K) (M : Matrix (Fin 2) (Fin 2) v.F)
    (φ : v.F → Kˣ) : Prop :=
  ∀ X, L.act X w = (φ (M*X).trace : K) • w

theorem Layer.full (σ : order K →+* k)
    {w : Classes Γ U → K} (nw : w ≠ 0) {M : Matrix (Fin 2) (Fin 2) v.F} (reg : SplitRegular M)
    (given : ∀ Y g, v.Level m Y g → ∃ a : order K,
      ClassSet.translate K Γ U (e (v.i g)) w = a.val • w ∧
      σ a = (v.ψ (M * Y.map v.red).trace : k)) :
    ∃ φ : v.F → Kˣ, (∀ x y, φ (x+y) = φ x * φ y) ∧ (∃ y, φ y ≠ 1) ∧
      (∀ x, ∃ a : order K, a.val = (φ x : K) ∧ σ a = (v.ψ x : k)) ∧
      L.HasCharacter w M φ := by
  have all (X : Matrix (Fin 2) (Fin 2) v.F) : ∃ a : order K,
      L.act X w = a.val • w ∧ σ a = (v.ψ (M*X).trace : k) := by
    obtain ⟨Y,g,h,eq,act⟩ := L.reduce w reg.1 X
    obtain ⟨a,ha,red⟩ := given Y g h
    exact ⟨a,act.trans ha,by rwa [eq] at red⟩
  choose χ eig red using all
  have one : χ 0 = 1 := by
    have h : L.act 0 w = w := by simpa using L.scalar 0 w
    exact Subtype.ext (smul_left_injective K nw ((eig 0).symm.trans (h.trans (one_smul _ _).symm)))
  have plus (X Y) : χ (X+Y) = χ X * χ Y := by
    apply Subtype.ext
    rw [Subring.coe_mul]
    apply smul_left_injective K nw
    dsimp only
    rw [← eig,L.sum,eig,map_smul,eig,← mul_smul,mul_comm]
  obtain ⟨f,add,hf,values⟩ := lift_pairing σ v.card v.ψ v.add reg χ one plus red
  have nz (x : v.F) : (f x).val ≠ 0 := by
    intro zero
    have h : f x = 0 := Subtype.ext zero
    exact (v.ψ x).ne_zero ((hf x).symm.trans (by rw [h,map_zero]))
  let φ := fun x => Units.mk0 (f x).val (nz x)
  refine ⟨φ,fun x y => Units.ext ?_,?_,fun x => ⟨f x,rfl,hf x⟩,?_⟩
  · change (f (x+y)).val = (f x).val * (f y).val
    rw [add,Subring.coe_mul]
  · obtain ⟨x,hx⟩ := v.nt
    refine ⟨x,fun bad => hx (Units.ext ?_)⟩
    have h : f x = 1 := Subtype.ext (congrArg Units.val bad)
    rw [← hf,h,map_one,Units.val_one]
  intro X
  rw [eig,values]
  rfl

end
end ACSP.Balls
