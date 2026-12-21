import ACSP.ClassLevels
import ACSP.ClassNeighbors
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# From norm classes to quaternion classes

Within each norm class, right multiplication by the inverse of
one fixed representative reduces the problem to the norm-one
quotient. Its compact set of representatives suffices at every
open level.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section

variable {A T N : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group T] [TopologicalSpace T] [CommGroup N]
    {ν : A →* N} {Γ U : Subgroup A} {Δ : Subgroup T} {e : T →* A}

theorem finite_classes_of_compact (op : IsOpen (U : Set A))
    {K : Set A} (cp : IsCompact K)
    (cover : ∀ a, ∃ b ∈ K, mk Γ U b = mk Γ U a) : Finite (Classes Γ U) := by
  let _ : DiscreteTopology (A ⧸ U) := QuotientGroup.discreteTopology op
  let W := (QuotientGroup.mk : A → A ⧸ U) '' K
  have fin : W.Finite := (cp.image QuotientGroup.continuous_mk).finite_of_discrete
  let _ := fin.fintype
  have pick (x : W) : ∃ y : A, QuotientGroup.mk y = x.val := QuotientGroup.mk_surjective x.val
  choose r hr using pick
  refine Finite.of_surjective (fun x => mk Γ U (r x)) ?_
  intro c
  obtain ⟨b,hb,h⟩ := cover c.out
  let x : W := ⟨QuotientGroup.mk b,b,hb,rfl⟩
  refine ⟨x,Eq.trans ?_ (h.trans (out_eq' c))⟩
  apply DoubleCoset.eq.mpr
  exact ⟨1,Γ.one_mem,_,QuotientGroup.eq.mp (hr x),by simp⟩

namespace NormKernel
variable (C : NormKernel ν Γ Δ e)

include C in
theorem finite_classes (op : IsOpen (U : Set A))
    (fin : Finite (N ⧸ (Γ.map ν ⊔ U.map ν))) : Finite (Classes Γ U) := by
  let f := fun a : A => (QuotientGroup.mk (ν a) : N ⧸ (Γ.map ν ⊔ U.map ν))
  let b := fun q : Set.range f => q.property.choose
  obtain ⟨K,cp,cover⟩ := C.classes
  let S := fun q => (fun y => e y * b q) '' K
  have compact : IsCompact (⋃ q, S q) := isCompact_iUnion fun q =>
    cp.image (C.emb.continuous.mul continuous_const)
  apply finite_classes_of_compact op compact
  intro a
  let q := Set.rangeFactorization f a
  have h : f (b q) = f a := q.property.choose_spec
  obtain ⟨_,⟨γ,hγ,rfl⟩,_,⟨u,hu,rfl⟩,hn⟩ := Subgroup.mem_sup.mp (QuotientGroup.eq.mp h)
  have norm : γ⁻¹ * a * u⁻¹ * (b q)⁻¹ ∈ ν.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,map_inv]
    have eq := eq_inv_mul_iff_mul_eq.mp hn
    rw [← eq,mul_left_comm (ν (b q)),inv_mul_cancel_left,mul_inv_cancel_right,mul_inv_cancel]
  rw [← C.kernel] at norm
  obtain ⟨t,ht⟩ := norm
  obtain ⟨δ,hδ,y,hy,rfl⟩ := cover t
  have hδ' : e δ ∈ Γ := (show δ ∈ Γ.comap e by rw [C.points]; exact hδ)
  refine ⟨e y * b q, Set.mem_iUnion.mpr ⟨q,y,hy,rfl⟩, DoubleCoset.eq.mpr
    ⟨γ * e δ,Γ.mul_mem hγ hδ',u,hu,?_⟩⟩
  rw [map_mul] at ht
  calc
    a = γ * (γ⁻¹ * a * u⁻¹ * (b q)⁻¹) * b q * u := by group
    _ = _ := by rw [← ht]; simp only [mul_assoc]

variable [TopologicalSpace N] [IsTopologicalGroup N]

omit [IsTopologicalGroup A] in
theorem finite_norm_classes (compact : CompactClasses (Γ.map ν)) (openNorm : IsOpenMap ν)
    (op : IsOpen (U : Set A)) : Finite (N ⧸ (Γ.map ν ⊔ U.map ν)) := by
  let M := Γ.map ν ⊔ U.map ν
  have openU : IsOpen (U.map ν : Set N) := openNorm _ op
  have openM : IsOpen (M : Set N) := by
    apply M.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset (openU.mem_nhds (U.map ν).one_mem)
      (show U.map ν ≤ M from le_sup_right)
  let _ : DiscreteTopology (N ⧸ M) := QuotientGroup.discreteTopology openM
  obtain ⟨K,cp,cover⟩ := compact
  let W := (QuotientGroup.mk : N → N ⧸ M) '' K
  have fin : W.Finite := (cp.image QuotientGroup.continuous_mk).finite_of_discrete
  let _ := fin.fintype
  refine Finite.of_surjective (fun w : W => w.val) ?_
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨δ,hδ,b,hb,rfl⟩ := cover a
  have mem : δ ∈ M := (show Γ.map ν ≤ M from le_sup_left) hδ
  refine ⟨⟨QuotientGroup.mk b,b,hb,rfl⟩,?_⟩
  change QuotientGroup.mk b = (QuotientGroup.mk (δ*b) : N ⧸ M)
  rw [mul_comm δ,QuotientGroup.mk_mul_of_mem _ mem]

include C in
theorem finite_of_open_norm (compact : CompactClasses (Γ.map ν)) (openNorm : IsOpenMap ν)
    (op : IsOpen (U : Set A)) : Finite (Classes Γ U) :=
  C.finite_classes op (finite_norm_classes compact openNorm op)


end NormKernel
end
end ACSP.ClassSet
