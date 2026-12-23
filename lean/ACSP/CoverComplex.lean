import ACSP.ChartIntersections
import ACSP.DiagramSimplex

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

abbrev family := ∀ J : Finset ι, Sections p M (patch W J)

def entry (x : family p W M) (J : Finset ι) {U : X.Opens} (a : U ≤ patch W J) :=
  restrict p M a (x J)

omit [DecidableEq ι] in
theorem entry_eq (x : family p W M) {J K : Finset ι} {U : X.Opens}
    (a : U ≤ patch W J) (b : U ≤ patch W K) (e : J = K) :
    entry p W M x J a = entry p W M x K b := by
  subst K
  rfl

def diff : family p W M →ₗ[k] family p W M where
  toFun x J := ∑ i ∈ J, entry p W M x (J.erase i) (patch_anti W (Finset.erase_subset _ _))
  map_add' x y := by
    funext J
    simp only [entry,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext J
    simp only [entry,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem entry_diff (x : family p W M) (J : Finset ι) {U : X.Opens} (a : U ≤ patch W J) :
    entry p W M (diff p W M x) J a =
      ∑ i ∈ J, entry p W M x (J.erase i) (a.trans (patch_anti W (Finset.erase_subset _ _))) := by
  unfold entry
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,entry,map_sum,restrict_trans]

omit [DecidableEq ι] in
theorem entry_self (x : family p W M) (J : Finset ι) : entry p W M x J le_rfl = x J :=
  LineAtlas.restrict_id _

theorem square [CharP k 2] (x : family p W M) : diff p W M (diff p W M x) = 0 := by
  funext J
  let f (i j : ι) := entry p W M x ((J.erase i).erase j)
    (patch_anti W ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  trans ∑ i ∈ J, ∑ j ∈ J.erase i, f i j
  · exact Finset.sum_congr rfl fun i _ => entry_diff p W M x _ _
  rw [Finset.sum_sigma' (σ := fun _ => ι) J (fun i => J.erase i) f]
  refine Finset.sum_involution (fun ij _ => ⟨ij.2,ij.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change f i j + f j i = 0
    have e : f i j = f j i := entry_eq p W M x _ _ Finset.erase_right_comm
    rw [e]
    exact Diagram.twice (k := k) _
  · rintro ⟨i,j⟩ h _ eq
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1 (congrArg Sigma.fst eq)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj',Finset.mem_erase.mpr ⟨ne.symm,hi⟩⟩
  · exact fun _ _ => rfl

end
end ACSP.Polarization.Finiteness.CoverComplex
