import ACSP.WildCohomology
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-! # Reading the homogeneous continuous resolution on lists of vertices -/
namespace ACSP.Wild
open TopRep CategoryTheory
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Field k] [TopologicalSpace k] [DiscreteTopology k] (χ : W →* kˣ)

def rootModule : TopRep k W := TopRep.of (X := k) {
  toMonoidHom.toFun := fun g => {
    toFun := fun x => (χ g : k) * x
    map_add' := mul_add _
    map_smul' := fun a b => mul_left_comm _ _ _
    cont := continuous_of_discreteTopology }
  toMonoidHom.map_one' := by apply ContinuousLinearMap.ext; intro x; change (χ 1 : k) * x = x; simp
  toMonoidHom.map_mul' := by
    intro g h
    apply ContinuousLinearMap.ext; intro x
    change (χ (g*h) : k) * x = (χ g : k) * ((χ h : k) * x)
    simp [mul_assoc] }

abbrev Term (n : ℕ) := (resolutionX (rootModule χ) n).V

def readTerm : (n : ℕ) → Term χ n → List W → k
  | 0, x, [] => x
  | 0, _, _ :: _ => 0
  | _ + 1, _, [] => 0
  | n + 1, f, a :: l => readTerm n (f a) l

theorem readTerm_injective (n : ℕ) : Function.Injective (readTerm χ n) := by
  induction n with
  | zero => exact fun _ _ e => congrFun e []
  | succ n ih =>
    intro f g e
    exact ContinuousMap.ext fun a => ih (funext fun l => congrFun e (a :: l))

theorem readTerm_length (n : ℕ) (f : Term χ n) (l : List W) (h : l.length ≠ n) :
    readTerm χ n f l = 0 := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [readTerm]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ih (f a) l (by simpa using h)

theorem readTerm_zero (n : ℕ) : readTerm χ n 0 = 0 := by
  funext l
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih => cases l with
    | nil => rfl
    | cons a l => exact ih l

theorem readTerm_sub (n : ℕ) (x y : Term χ n) :
    readTerm χ n (x-y) = readTerm χ n x - readTerm χ n y := by
  funext l
  induction n generalizing l with
  | zero => cases l <;> first | rfl | simp [readTerm]
  | succ n ih =>
    cases l with
    | nil => simp [readTerm]
    | cons a l => exact ih (x a) (y a) l

end
end ACSP.Wild

