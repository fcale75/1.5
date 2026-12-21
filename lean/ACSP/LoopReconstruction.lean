import ACSP.LoopCharacters
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Reconstructing a class from its characters on the fundamental groups

Choose paths to a common basepoint on each component. On concatenating
two paths, the two trips to the middle vertex cancel. -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient

def closePath {a b : X} (χ : loopCharacters X k) (s : Q a x) (p : Q x y)
    (t : Q b y) (e : a = b) : k :=
  χ.val a (s.trans (p.trans (t.cast e rfl).symm))

theorem close_trans {a b c : X} (χ : loopCharacters X k) (s : Q a x) (p : Q x y)
    (t : Q b y) (q : Q y z) (u : Q c z) (e : a = b) (h : b = c) :
    closePath χ s p t e + closePath χ t q u h = closePath χ s (p.trans q) u (e.trans h) := by
  subst b c
  simp only [closePath,cast_rfl_rfl,← χ.property.1,trans_assoc]
  rw [← trans_assoc t.symm t,symm_trans,refl_trans]

theorem anchor_eq (p : Q x y) : anchor x = anchor y := by
  obtain ⟨p,rfl⟩ := mk_surjective p
  simpa only [p.source,p.target] using
    (show anchor (p 0) = anchor (p 1) from same_anchor p.toContinuousMap)

def fromLoops (χ : loopCharacters X k) (p : Q x y) : k :=
  closePath χ (mk (anchor_joined x).symm.somePath) p
    (mk (anchor_joined y).symm.somePath) (anchor_eq p)

theorem sum_fromLoops (χ : loopCharacters X k) (p : Q x y) (q : Q y z) :
    fromLoops χ p + fromLoops χ q = fromLoops χ (p.trans q) :=
  close_trans χ _ p _ q _ (anchor_eq p) (anchor_eq q)

def readEdge (χ : loopCharacters X k) (p : C(I,X)) : k :=
  fromLoops χ (mk (⟨p,rfl,rfl⟩ : Path (p 0) (p 1)))

theorem read_path (χ : loopCharacters X k) (p : Path x y) :
    readEdge χ p.toContinuousMap = fromLoops χ (mk p) := by
  rcases p with ⟨p,rfl,rfl⟩
  rfl

theorem read_triangle (χ : loopCharacters X k) (s : C(triangle,X)) :
    readEdge χ (s.comp e₀₁) + readEdge χ (s.comp e₁₂) = readEdge χ (s.comp e₀₂) := by
  let p : Path v₀ v₁ := ⟨e₀₁,rfl,rfl⟩
  let q : Path v₁ v₂ := ⟨e₁₂,e₁₂_zero,e₁₂_one⟩
  let r : Path v₀ v₂ := ⟨e₀₂,rfl,rfl⟩
  have h := (SimplyConnectedSpace.paths_homotopic (p.trans q) r).map s
  rw [Path.map_trans] at h
  change readEdge χ (p.map s.continuous).toContinuousMap +
    readEdge χ (q.map s.continuous).toContinuousMap = readEdge χ (r.map s.continuous).toContinuousMap
  rw [read_path,read_path,read_path,sum_fromLoops,← mk_trans,Path.Homotopic.Quotient.eq.mpr h]

theorem loops_surjective : Function.Surjective (loops X k) := by
  intro χ
  let w : cocycles X k := ⟨readEdge χ,read_triangle χ⟩
  refine ⟨(boundary X k).range.mkQ w,Subtype.ext ?_⟩
  funext x p
  obtain ⟨p,rfl⟩ := mk_surjective (FundamentalGroup.toPath p)
  change readEdge χ p.toContinuousMap = χ.val x (mk p)
  rw [read_path,fromLoops,closePath,cast_rfl_rfl]
  exact χ.property.2 _ _ _ _

def fundamentalCharacters (X k : Type) [TopologicalSpace X] [Field k] :
    H1 X k ≃ₗ[k] loopCharacters X k :=
  LinearEquiv.ofBijective (loops X k) ⟨loops_injective,loops_surjective⟩

end
end ACSP.Picard.Singular
