import ACSP.ExteriorAffineOpen
import ACSP.AmpleBySections

/-! # The exterior product of ample line bundles is ample -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable {J : Type}

theorem cuts.sum (Q : PicardSystem P.left B) (b : J → B) (U : J → Set P.left)
    (h : ∀ i, cuts Q (b i) (U i)) (s : Finset J) :
    cuts Q (∑ i ∈ s, b i) {x | ∀ i ∈ s, x ∈ U i} := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    obtain ⟨t,ht⟩ := Q.unit_section
    refine ⟨t,?_⟩
    ext x
    exact ⟨fun _ i hi => (Finset.notMem_empty i hi).elim,fun _ => ⟨⊤,le_rfl,trivial,ht⟩⟩
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne]
    have e : {x | ∀ j ∈ insert i s, x ∈ U j} = U i ∩ {x | ∀ j ∈ s, x ∈ U j} := by
      ext x
      simp only [Set.mem_ofPred_eq,Finset.forall_mem_insert,Set.mem_inter_iff]
    rw [e]
    exact (h i).add ih

variable [Fintype J] (p : J → (P ⟶ X))
    (lim : IsLimit (Fan.mk (f := fun _ : J => X) P p))
    (R : PicardSystem X.left A) (Q : PicardSystem P.left B)

include lim in
theorem ample_exterior (a : J → A) (h : ∀ i, ample (R.rep (a i))) :
    ample (Q.rep (∑ i, R.pullClass Q (p i).left (a i))) := by
  apply (ample_iff Q _).mpr
  intro x
  choose n pos V m aff gen using fun i => (ample_iff R _).mp (h i) ((p i).left x)
  let N := ∏ j, n j
  have hn : 0 < N := Finset.prod_pos fun i _ => pos i
  refine ⟨N,hn,⨅ i, (p i).left ⁻¹ᵁ V i,(mem_box p V x).mpr m,affine_box p lim V aff,?_⟩
  let U := fun i => (p i).left ⁻¹' (V i : Set X.left)
  have eq : ((⨅ i, (p i).left ⁻¹ᵁ V i : P.left.Opens) : Set P.left) =
      {y | ∀ i ∈ (Finset.univ : Finset J), y ∈ U i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_const]
    exact mem_box p V y
  rw [eq,Finset.smul_sum]
  apply cuts.sum Q _ U
  intro i
  rw [← map_nsmul]
  apply cuts.pull
  let s := Finset.univ.erase i
  have e : N = (∏ j ∈ s, n j) * n i :=
    (Finset.prod_erase_mul _ n (Finset.mem_univ i)).symm
  rw [e, mul_smul]
  exact (gen i).power (Finset.prod_pos fun j _ => pos j)

end
end ACSP.Polarization
