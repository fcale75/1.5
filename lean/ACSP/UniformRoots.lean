import ACSP.MatrixRoots
import ACSP.DirectFactor

/-!
# Uniform choice when the local subgroup moves

Write each local inclusion as a conjugate of i by b close to one.
In the fixed group take the root of b⁻¹ x b. The same neighborhoods
work for every such b. Only the component x at the auxiliary place
has to be small.
-/
namespace ACSP.Detection
open Filter Topology
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] {i : H →* G}

theorem uniform_roots (emb : IsEmbedding i) (roots : LocalPower.AtOne H)
    {t : G} (inside : t ∈ i.range) {U K : Set G} (near : U ∈ 𝓝 t) (small : K ∈ 𝓝 1)
    {m : ℕ} (hm : 0 < m) :
    ∃ B ∈ 𝓝 (1:G), ∃ V ∈ 𝓝 (1:G), ∀ b ∈ B,
      (∃ h : H, b * i h * b⁻¹ ∈ U) ∧
      ∀ x : H, b * i x * b⁻¹ ∈ V → ∃ y : H, y^m = x ∧ b * i y * b⁻¹ ∈ K := by
  have f : Continuous (fun p : G × H => p.1 * i p.2 * p.1⁻¹) :=
    (continuous_fst.mul (emb.continuous.comp continuous_snd)).mul continuous_fst.inv
  have small' := f.tendsto (1,1)
  simp only [map_one,mul_one,inv_one] at small'
  obtain ⟨B,hB,W,hW,safe⟩ := mem_nhds_prod_iff.mp (small' small)
  obtain ⟨Z,hZ,hz⟩ := (roots m hm _ hW).exists_mem
  rw [emb.isInducing.nhds_eq_comap,map_one,mem_comap] at hZ
  obtain ⟨D,hD,sub⟩ := hZ
  have g : Continuous (fun p : G × G => p.1⁻¹ * p.2 * p.1) :=
    (continuous_fst.inv.mul continuous_snd).mul continuous_fst
  have d := g.tendsto (1,1)
  simp only [mul_one,inv_one] at d
  obtain ⟨C,hC,V,hV,back⟩ := mem_nhds_prod_iff.mp (d hD)
  have u : Tendsto (fun b => b * t * b⁻¹) (𝓝 1) (𝓝 t) := by
    have c : Continuous (fun b => b * t * b⁻¹) :=
      (continuous_id.mul continuous_const).mul continuous_id.inv
    simpa only [one_mul,inv_one,mul_one] using c.tendsto 1
  refine ⟨B ∩ C ∩ {b | b * t * b⁻¹ ∈ U},inter_mem (inter_mem hB hC) (u near),V,hV,?_⟩
  rintro b ⟨⟨hb,hc⟩,hu⟩
  refine ⟨?_,?_⟩
  · obtain ⟨a,ha⟩ := inside
    exact ⟨a,by rw [ha]; exact hu⟩
  intro x hx
  have mem : i x ∈ D := by
    have r : b⁻¹ * (b * i x * b⁻¹) * b ∈ D :=
      back (show (b,b * i x * b⁻¹) ∈ C ×ˢ V from ⟨hc,hx⟩)
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using r
  obtain ⟨y,hy,eq⟩ := hz x (sub mem)
  exact ⟨y,eq,safe (show (b,y) ∈ B ×ˢ W from ⟨hb,hy⟩)⟩

variable {R : Type*} [Group R] (v : Factor R G)

/-- Projection to the component, viewed again in the adelic group. -/
def Factor.part : G →* G := v.incl.comp v.proj

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Factor.transport_part (b : G) (g : G) (loc : v.part g = g) :
    b * g * b⁻¹ = v.part b * g * (v.part b)⁻¹ := by
  obtain ⟨x,rfl⟩ : g ∈ v.incl.range := ⟨_,loc⟩
  have e : b * v.incl x = v.part b * v.incl x * (v.part b)⁻¹ * b :=
    v.conjugates b (v.image x)
  rw [e,mul_inv_cancel_right]

theorem trim_commutator {O V : Set G} (op : IsOpen O) (acc : (1:G) ∈ closure O)
    (s : G) (ct : Continuous v.part) (hV : V ∈ 𝓝 (1:G)) :
    ∃ D : Set G, IsOpen D ∧ (1:G) ∈ closure D ∧ D ⊆ O ∧ ∀ g ∈ D, v.part ⁅g,s⁆ ∈ V := by
  have c : Continuous (fun g : G => v.part ⁅g,s⁆) :=
    ct.comp (((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const)
  have one : v.part ⁅(1:G),s⁆ ∈ interior V := by
    simpa [commutatorElement_def] using (mem_interior_iff_mem_nhds.mpr hV)
  let T := (fun g : G => v.part ⁅g,s⁆) ⁻¹' interior V
  have ot : IsOpen T := isOpen_interior.preimage c
  refine ⟨O ∩ T,op.inter ot,?_,Set.inter_subset_left,fun _ h => interior_subset h.2⟩
  rw [mem_closure_iff_nhds] at acc ⊢
  intro D hD
  obtain ⟨g,⟨gd,gt⟩,go⟩ := acc (D ∩ T) (inter_mem hD (ot.mem_nhds one))
  exact ⟨g,gd,go,gt⟩

end ACSP.Detection
