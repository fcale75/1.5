import ACSP.AdelicGroups
import ACSP.AdelicClosure

/-!
# Strong approximation in the restricted product

Given a finite set of primes, approximate the prescribed local elements
there and stay integral everywhere else. This is equivalent to inclusion
of the restricted product of the local subgroups in the closure of the
rational subgroup.
-/
namespace ACSP.Arithmetic
open Topology Filter RestrictedProduct
noncomputable section
variable {ι R : Type} [Group R] {L : LocalGroups ι} (ρ : R →* L.H)
    (S : Subgroup R) (T : ∀ v, Subgroup (L.G v))

def StrongApproximation : Prop :=
  ∀ s : Set ι, s.Finite → ∀ y : ∀ v, L.G v, (∀ v ∈ s, y v ∈ T v) →
    ∀ U : ∀ v, Set (L.G v), (∀ v ∈ s, U v ∈ 𝓝 (y v)) →
      ∃ g ∈ S, (∀ v ∈ s, ρ g v ∈ U v) ∧ ∀ v ∉ s, ρ g v ∈ L.K v

variable {ρ S T}

theorem StrongApproximation.closure (h : StrongApproximation ρ S T) (y : L.H)
    (hy : ∀ v, y v ∈ T v) : y ∈ adelic ρ S := by
  classical
  apply mem_closure_iff_nhds.mpr
  intro W hW
  let D := {v | y v ∈ L.K v}
  have big : cofinite ≤ 𝓟 D := le_principal_iff.mpr y.eventually
  let a : RestrictedProduct L.G (fun i => (L.K i : Set (L.G i))) (𝓟 D) :=
    RestrictedProduct.mk y (eventually_principal.mpr fun _ hv => hv)
  have hw : inclusion L.G _ big ⁻¹' W ∈ 𝓝 a :=
    (continuous_inclusion big).continuousAt (x := a) hW
  rw [isEmbedding_coe_of_principal.nhds_eq_comap,mem_comap] at hw
  obtain ⟨V,hV,sub⟩ := hw
  rw [nhds_pi,Filter.mem_pi] at hV
  obtain ⟨s,fin,U,near,small⟩ := hV
  let A (v : ι) := if v ∈ D then U v ∩ (L.K v : Set (L.G v)) else U v
  have n (v : ι) : A v ∈ 𝓝 (y v) := by
    unfold A
    split
    · exact inter_mem (near v) ((L.K v).isOpen.mem_nhds ‹v ∈ D›)
    exact near v
  have finite : Dᶜ.Finite := eventually_cofinite.mp y.eventually
  obtain ⟨g,hg,inside,outside⟩ := h (s ∪ Dᶜ) (fin.union finite) y (fun v _ => hy v)
    A (fun v _ => n v)
  have integral (v : ι) (hv : v ∈ D) : ρ g v ∈ L.K v := by
    by_cases e : v ∈ s ∪ Dᶜ
    · have ha := inside v e
      simp only [A,hv,↓reduceIte] at ha
      exact ha.2
    exact outside v e
  let b : RestrictedProduct L.G (fun i => (L.K i : Set (L.G i))) (𝓟 D) :=
    RestrictedProduct.mk (ρ g) (eventually_principal.mpr integral)
  refine ⟨ρ g,?_,g,hg,rfl⟩
  apply sub (a := b)
  apply small
  intro v hv
  have ha := inside v (Or.inl hv)
  unfold A at ha
  split at ha
  · exact ha.1
  exact ha

theorem strongApproximation_iff : StrongApproximation ρ S T ↔
    ∀ y : L.H, (∀ v, y v ∈ T v) → y ∈ adelic ρ S := by
  classical
  refine ⟨fun h => h.closure,?_⟩
  intro h s fin f hf U near
  let a (v : ι) := if v ∈ s then f v else 1
  have away (v : ι) (hv : v ∉ s) : a v ∈ L.K v := by
    simp [a,hv]
  let y : L.H := RestrictedProduct.mk a (mem_of_superset fin.compl_mem_cofinite (fun v hv => away v hv))
  have hy : ∀ v, y v ∈ T v := by
    intro v
    change a v ∈ T v
    by_cases e : v ∈ s
    · simpa [a,e] using hf v e
    simp [a,e]
  let W := {z : L.H | ∀ v ∉ s, z v ∈ L.K v}
  have op : IsOpen W :=
    isOpen_forall_imp_mem (R := L.G) (A := fun v => (L.K v : Set _))
      (fun v => (L.K v).isOpen) (p := fun v => v ∉ s)
  have cond : s.pi U ∈ 𝓝 (y : ∀ v, L.G v) := by
    apply set_pi_mem_nhds fin
    intro v hv
    change U v ∈ 𝓝 (a v)
    simpa [a,hv] using near v hv
  have inside : {z : L.H | ∀ v ∈ s, z v ∈ U v} ∈ 𝓝 y :=
    continuous_coe.continuousAt cond
  obtain ⟨_,⟨hu,hw⟩,g,hg,rfl⟩ := mem_closure_iff_nhds.mp (h y hy) _
    (inter_mem inside (op.mem_nhds away))
  exact ⟨g,hg,hu,hw⟩

theorem StrongApproximation.factor (h : StrongApproximation ρ S T) (v : ι)
    {g : L.G v} (hg : g ∈ T v) : (L.factor v).incl g ∈ adelic ρ S := by
  apply h.closure
  intro w
  change (L.factor w).proj ((L.factor v).incl g) ∈ T w
  by_cases e : w = v
  · subst w
    rwa [(L.factor v).left]
  rw [L.disjoint e]
  exact (T w).one_mem

theorem StrongApproximation.dense (h : StrongApproximation ρ ⊤ (fun _ => ⊤)) :
    DenseRange ρ := by
  intro y
  have hy := h.closure y (fun _ => Subgroup.mem_top _)
  rw [adelic,Subgroup.map_top] at hy
  exact hy

end
end ACSP.Arithmetic
