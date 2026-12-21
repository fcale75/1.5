import ACSP.Defect

/-!
# Uniform neighborhoods in the detection argument

A nonzero commutator value persists when the kernel element z is
perturbed and the adelic image of its conjugator t is perturbed.
Properness gives neighborhoods working for all lifts simultaneously.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement

variable {E A k : Type*} [Group E] [TopologicalSpace E] [Group A] [Field k]
    {p : E →* A}

def conjugate (t : E) (x : p.ker) : p.ker :=
  ⟨t*x.val*t⁻¹,Subgroup.Normal.conj_mem inferInstance _ x.property _⟩

theorem same_value (f : V p.ker k) {t u : E} (eq : p u = p t) (x : p.ker) :
    f.val (conjugate u x) = f.val (conjugate t x) := by
  let d : p.ker := ⟨u*t⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]⟩
  have e : conjugate u x = d * conjugate t x * d⁻¹ := by
    apply Subtype.ext
    change u*x.val*u⁻¹ = (u*t⁻¹)*(t*x.val*t⁻¹)*(u*t⁻¹)⁻¹
    group
  rw [e,at_conj]

variable [IsTopologicalGroup E] [TopologicalSpace A]

theorem uniform (proper : IsProperMap p) (f : V p.ker k) (t : E) (z : p.ker)
    (ne : f.val (conjugate t z) ≠ f.val z) :
    ∃ U ∈ 𝓝 (p t), ∃ W ∈ 𝓝 z.val, ∀ u b : E, p u ∈ U → b ∈ W →
      ∀ h : ⁅u,b⁆ ∈ p.ker, f.val ⟨⁅u,b⁆,h⟩ ≠ 0 := by
  obtain ⟨O,op,pre⟩ := isOpen_induced_iff.mp (f.property.2.isClosed_fiber 0).isOpen_compl
  let F : E × E → E := fun y => ⁅y.1,y.2⁆
  have cont : Continuous F := by
    simp only [F,commutatorElement_def]
    exact ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  have all : (p ⁻¹' {p t}) ×ˢ {z.val} ⊆ F ⁻¹' O := by
    rintro ⟨u,b⟩ ⟨hu,hb⟩
    obtain rfl : b = z.val := hb
    have mem : ⁅u,z.val⁆ ∈ p.ker := comm_mem (by
      rw [MonoidHom.mem_ker.mp z.property]; exact Commute.one_right _)
    change (⟨⁅u,z.val⁆,mem⟩ : p.ker) ∈ Subtype.val ⁻¹' O
    rw [pre]
    change f.val ⟨⁅u,z.val⁆,mem⟩ ≠ 0
    rw [comm_value]
    exact sub_ne_zero.mpr ((same_value f hu z).trans_ne ne)
  obtain ⟨B,W,hB,hW,sub,hz,good⟩ := generalized_tube_lemma
    (proper.isCompact_preimage isCompact_singleton) isCompact_singleton (op.preimage cont) all
  let U := (p '' Bᶜ)ᶜ
  have near : p t ∈ U := by
    rintro ⟨y,hy,e⟩
    exact hy (sub e)
  refine ⟨U,(proper.isClosedMap _ hB.isClosed_compl).isOpen_compl.mem_nhds near,
    W,hW.mem_nhds (hz rfl),?_⟩
  intro u b hu hb h
  have ub : u ∈ B := by_contra fun hn => hu ⟨u,hn,rfl⟩
  have m : (⟨⁅u,b⁆,h⟩ : p.ker) ∈ Subtype.val ⁻¹' O :=
    good (show (u,b) ∈ B ×ˢ W from ⟨ub,hb⟩)
  rw [pre] at m
  exact m

theorem neighborhoods (proper : IsProperMap p) (f : V p.ker k) (t : E) (z : p.ker)
    (ne : f.val (conjugate t z) ≠ f.val z) :
    ∃ U ∈ 𝓝 (p t), ∃ B ∈ 𝓝 (1 : E), ∃ Z ∈ 𝓝 z.val,
      ∀ u b a : E, p u ∈ U → b ∈ B → a ∈ Z →
        ∀ h : ⁅u,b⁻¹*a⁆ ∈ p.ker, f.val ⟨⁅u,b⁻¹*a⁆,h⟩ ≠ 0 := by
  obtain ⟨U,hU,W,hW,good⟩ := uniform proper f t z ne
  have h : (fun x : E × E => x.1⁻¹*x.2) ⁻¹' W ∈ 𝓝 ((1 : E),z.val) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds
      (by simpa using hW)
  obtain ⟨B,hB,Z,hZ,sub⟩ := mem_nhds_prod_iff.mp h
  exact ⟨U,hU,B,hB,Z,hZ,fun u b a hu hb ha =>
    good u _ hu (sub (show (b,a) ∈ B ×ˢ Z from ⟨hb,ha⟩))⟩

end ACSP.Detection
