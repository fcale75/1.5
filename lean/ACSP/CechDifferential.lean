import ACSP.CechRestrictions

/-!
# The Čech differential for a sheaf in characteristic two

Index by subsets of the finite cover. The two ways to delete a pair
of indices give the same restriction and cancel in characteristic two.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

abbrev indices (n : ℕ) := {J : Finset X // J ⊆ D.I ∧ J.card = n+1}

abbrev group (n : ℕ) := (J : indices D n) → term p M D J.val

def readAt (n : ℕ) (J : Finset X) : group p M D n →ₗ[k] term p M D J :=
  if h : J ⊆ D.I ∧ J.card = n+1 then
    { toFun := fun x => x ⟨J,h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

set_option maxHeartbeats 800000

def d (n : ℕ) : group p M D n →ₗ[k] group p M D (n+1) :=
  LinearMap.pi fun J : indices D (n+1) => ∑ i ∈ J.val, (res p M D (Finset.erase_subset i J.val)).comp
    (readAt p M D n (J.val.erase i))

theorem d_apply {n : ℕ} (x : group p M D n) (J : indices D (n+1)) :
    d p M D n x J = ∑ i ∈ J.val, res p M D (Finset.erase_subset i J.val)
      (readAt p M D n (J.val.erase i) x) := by
  simp only [d,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply]

theorem read_d {n : ℕ} (x : group p M D n) {J : Finset X}
    (h : J ⊆ D.I ∧ J.card = n + 2) :
    readAt p M D (n+1) J (d p M D n x) =
      ∑ i ∈ J, res p M D (Finset.erase_subset i J) (readAt p M D n (J.erase i) x) := by
  rw [readAt,dite_eq_left h]
  exact d_apply p M D x ⟨J,h⟩

theorem double_delete {n : ℕ} (x : group p M D n) (J : Finset X) (i j : X) :
    res p M D ((Finset.erase_subset j (J.erase i)).trans (Finset.erase_subset i J))
      (readAt p M D n ((J.erase i).erase j) x) =
    res p M D ((Finset.erase_subset i (J.erase j)).trans (Finset.erase_subset j J))
      (readAt p M D n ((J.erase j).erase i) x) := by
  let f (K : Finset X) (h : K ⊆ J) := res p M D h (readAt p M D n K x)
  have aux {K L : Finset X} (h : K ⊆ J) (g : L ⊆ J) (e : K = L) : f K h = f L g := by
    subst L
    rfl
  exact aux _ _ Finset.erase_right_comm

theorem square [CharP k 2] (n : ℕ) (x : group p M D n) :
    d p M D (n+1) (d p M D n x) = 0 := by
  funext J
  rw [d_apply]
  let f (i j : X) := res p M D
    ((Finset.erase_subset j (J.val.erase i)).trans (Finset.erase_subset i J.val))
    (readAt p M D n ((J.val.erase i).erase j) x)
  trans ∑ i ∈ J.val, ∑ j ∈ J.val.erase i, f i j
  · apply Finset.sum_congr rfl
    intro i hi
    have h : J.val.erase i ⊆ D.I ∧ (J.val.erase i).card = n+2 :=
      ⟨(Finset.erase_subset _ _).trans J.property.1,by
        rw [Finset.card_erase_of_mem hi,J.property.2]; omega⟩
    rw [read_d p M D x h,map_sum]
    exact Finset.sum_congr rfl (fun j _ => res_trans p M D _ _ _)
  · rw [Finset.sum_sigma' (σ := fun _ => X) J.val (fun i => J.val.erase i) f]
    refine Finset.sum_involution (fun ij _ => ⟨ij.2,ij.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ _
      change f i j + f j i = 0
      have eq : f i j = f j i := double_delete p M D x _ i j
      rw [eq]
      exact Cover.twice (k := k) _
    · rintro ⟨i,j⟩ h _ eq
      exact (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1 (congrArg Sigma.fst eq)
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
      obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_sigma.mpr ⟨hj',Finset.mem_erase.mpr ⟨ne.symm,hi⟩⟩
    · exact fun _ _ => rfl

end
end ACSP.Inversion.ProjectivePair.Cech
