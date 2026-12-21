import ACSP.WildCohomology
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! # Continuous homogeneous cochains on tuples

Identify the differential in the prism calculation with the usual
alternating sum over the face maps of the homogeneous bar resolution. -/
namespace ACSP.Wild
noncomputable section
variable {W k : Type} [Field k] {n : ℕ}

def alternating (f : (Fin n → W) → k) (x : Fin (n+1) → W) : k :=
  ∑ i : Fin (n+1), (-1:k)^i.val * f (x ∘ i.succAbove)

theorem d_tuple (f : List W → k) (x : Fin (n+1) → W) :
    d f (List.ofFn x) = alternating (fun y : Fin n → W => f (List.ofFn y)) x := by
  induction n generalizing f with
  | zero => simp [d,alternating,List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ,d,ih]
    unfold alternating
    rw [Fin.sum_univ_succ (n := n+1)]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,Fin.val_succ,
      pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.ofFn_succ (f := x ∘ i.succ.succAbove)]
    simp only [Function.comp_apply,Fin.succ_succAbove_succ,Fin.succ_succAbove_zero,front]
    rfl

theorem tuple_of_length (l : List W) (h : l.length = n) :
    ∃ x : Fin n → W, List.ofFn x = l := by
  subst n
  exact ⟨l.get,l.ofFn_get⟩

def onLists (f : (Fin n → W) → k) (xs : List W) : k :=
  if h : xs.length = n then f (fun i => xs.get (Fin.cast h.symm i)) else 0

theorem onLists_tuple (f : (Fin n → W) → k) (x : Fin n → W) :
    onLists f (List.ofFn x) = f x := by
  rw [onLists,dite_eq_left (List.length_ofFn)]
  congr 1
  funext i
  simp

theorem onLists_other (f : (Fin n → W) → k) (l : List W) (h : l.length ≠ n) :
    onLists f l = 0 := by rw [onLists,dite_eq_right h]

theorem d_other (f : (Fin n → W) → k) (l : List W) (h : l.length ≠ n+1) :
    d (onLists f) l = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    obtain ⟨x,hx⟩ := tuple_of_length (a :: l) (n := l.length+1) rfl
    rw [← hx,d_tuple,alternating]
    apply Finset.sum_eq_zero
    intro i _
    rw [onLists_other _ _ (by simpa using h),mul_zero]

theorem onLists_smooth [TopologicalSpace W] {f : (Fin n → W) → k}
    (h : IsLocallyConstant f) : Smooth (onLists f) := by
  intro X _ L lc
  by_cases len : L.length = n
  · obtain ⟨p,rfl⟩ := tuple_of_length L len
    have ct : Continuous (fun x : X => fun i => p i x) :=
      continuous_pi fun i => lc _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simp only [evaluate,List.map_ofFn,onLists_tuple]
    exact h.comp_continuous ct
  have e : (fun x => onLists f (evaluate L x)) = fun _ => 0 := by
    funext x
    exact onLists_other f _ (by simpa [evaluate] using len)
  rw [e]
  exact IsLocallyConstant.const _

omit [Field k] in
theorem tuples_smooth [TopologicalSpace W] {b : List W → k} (h : Smooth b) :
    IsLocallyConstant (fun x : Fin n → W => b (List.ofFn x)) := by
  let L := List.ofFn (fun i : Fin n => fun x : Fin n → W => x i)
  have e (x : Fin n → W) : evaluate L x = List.ofFn x := by
    unfold evaluate L
    rw [List.map_ofFn]
    rfl
  have lc : ∀ l ∈ L, Continuous l := by
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact continuous_apply _
  simpa only [e] using h _ L lc

theorem onLists_equivariant [Group W] {χ : W →* kˣ} {f : (Fin n → W) → k}
    (h : ∀ g x, f (fun i => g * x i) = (χ g : k) * f x) : Equivariant χ (onLists f) := by
  intro g l
  by_cases len : l.length = n
  · obtain ⟨p,rfl⟩ := tuple_of_length l len
    rw [List.map_ofFn,onLists_tuple,onLists_tuple]
    exact h g p
  rw [onLists_other _ _ (by simpa using len),onLists_other _ _ len,mul_zero]

end
end ACSP.Wild
