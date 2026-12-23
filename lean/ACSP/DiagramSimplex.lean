import ACSP.FiniteModuloLift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Basic

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

def diff : (Finset ι → V) →ₗ[k] (Finset ι → V) where
  toFun x J := ∑ i ∈ J, x (J.erase i)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

theorem twice [CharP k 2] (v : V) : v + v = 0 := by
  have two : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [← two_smul k v,two,zero_smul]

theorem square [CharP k 2] (x : Finset ι → V) : diff (k := k) (diff (k := k) x) = 0 := by
  funext J
  let f (i j : ι) := x ((J.erase i).erase j)
  change ∑ i ∈ J, ∑ j ∈ J.erase i, f i j = 0
  rw [Finset.sum_sigma' (σ := fun _ => ι) J (fun i => J.erase i) f]
  refine Finset.sum_involution (fun ij _ => ⟨ij.2,ij.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change x ((J.erase i).erase j) + x ((J.erase j).erase i) = 0
    rw [Finset.erase_right_comm]
    exact twice (k := k) _
  · rintro ⟨i,j⟩ h _ eq
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1 (congrArg Sigma.fst eq)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj',Finset.mem_erase.mpr ⟨ne.symm,hi⟩⟩
  · exact fun _ _ => rfl

def act (f : V →ₗ[k] W) : (Finset ι → V) →ₗ[k] (Finset ι → W) where
  toFun x J := f (x J)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem commute (f : V →ₗ[k] W) (x : Finset ι → V) :
    diff (k := k) (act f x) = act f (diff (k := k) x) := by
  funext J
  exact (map_sum f (fun i => x (J.erase i)) J).symm

end Diagram
end
end ACSP.Polarization.Finiteness
