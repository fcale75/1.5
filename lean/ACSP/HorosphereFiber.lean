import ACSP.HorosphereLift
import ACSP.HorosphereRotation

/-! # The fibers of the orbit map and the lift of a horosphere -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
local notation "j" => algebraMap ℝ D
variable [DecidableEq I] (i : I)
    [FiniteDimensional ℝ D] [ContinuousStar D] [CompleteSpace D]
    (ha : B.a < 0) (hb : B.b < 0) (pos : ∀ k, k ≠ i → 0 < (d k).val)
local notation "π" => axisImage B d i
local notation "X" => shell B d i

include ha hb pos in
theorem join_fiber (S : Set X) {g h : G} (same : π g = π h) (m : π g ∈ S) :
    JoinedIn ((π) ⁻¹' S) g h := by
  let A := Finset.univ.erase i
  have : SimplyConnectedSpace (fixedOutside B d A) :=
    definite_frame B d ha hb A fun k hk => pos k (Finset.mem_erase.mp hk).1
  have e : act g (basis i) = act h (basis i) := congrArg Subtype.val same
  have fix : act (g⁻¹*h) (basis i) = basis i := by
    rw [act_mul,← e,← act_mul,inv_mul_cancel,act_one]
  let u : fixedOutside B d A := ⟨g⁻¹*h,fun k hk => by
    have eq : k = i := by
      by_contra ne
      exact hk (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    rw [eq]; exact fix⟩
  let l : fixedOutside B d A → G := fun k => g * k.val
  have c : Continuous l := continuous_const.mul continuous_subtype_val
  have p := (joinedIn_univ.mpr (PathConnectedSpace.joined (origin B d A) u)).map c.continuousOn
  have a : l (origin B d A) = g := mul_one g
  have b : l u = h := mul_inv_cancel_left g h
  rw [a,b] at p
  refine p.mono ?_
  rintro _ ⟨k,_,rfl⟩
  have e : π (l k) = π g := by
    apply Subtype.ext
    change act (g*k.val) (basis i) = act g (basis i)
    rw [act_mul,k.property i (Finset.notMem_erase _ _)]
  exact show π (l k) ∈ S from e.symm ▸ m

include ha hb pos in
theorem lift_level (x : V) (xx : (H).h x x = 0) (r : ℝ) (pr : 0 < r)
    {g h : G} (a : norm B ((H).h x (π g).val) = r)
    (b : norm B ((H).h x (π h).val) = r) :
    JoinedIn {k : G | norm B ((H).h x (π k).val) = r} g h := by
  let S := {y : X | norm B ((H).h x y.val) = r}
  have path : JoinedIn S (π g) (π h) := by
    apply (IsInducing.subtypeVal.joinedIn_image (show π g ∈ S from a) (show π h ∈ S from b)).mp
    refine (join_level B d ha hb x xx _ _ pr (π g).property (π h).property a b).mono ?_
    rintro y ⟨u,v⟩
    exact ⟨⟨y,v⟩,u,rfl⟩
  obtain ⟨k,p,e⟩ := (axisMotion B d i).reach_in g (π h) S path
  exact p.trans (join_fiber B d i ha hb pos S e p.target_mem)

end
end ACSP.Arithmetic.RealIsometries
