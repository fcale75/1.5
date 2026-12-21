import ACSP.SubquotientLift
import ACSP.CompactGenerationSL
import ACSP.Neighbors

/-! # Finite-dimensional automorphic subquotients

A smooth finite-dimensional action has open kernel, which contains
the split norm-one factor. Lift a vector to a function fixed by this
kernel. Strong approximation now gives invariance under the full
norm-one group.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Picard Sp.Line Matrix
noncomputable section
variable {A T K X : Type} [Group A] [Group T] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace T] [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}

theorem smooth_open_kernel (sm : Smooth π) : IsOpen (π.ker : Set A) := by
  let b := Module.finBasis K X
  have near : ∀ᶠ g in 𝓝 (1 : A), ∀ i, π g (b i) = π 1 (b i) :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (sm (b i)) 1
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [near] with g hg
  apply MonoidHom.mem_ker.mpr
  rw [← map_one π]
  exact LinearEquiv.toLinearMap_injective (b.ext hg)

variable {P : Type} [NontriviallyNormedField P] [CharZero P]
    {e : T →* A} {i : SL P →* T} {Δ : Subgroup T}

omit [IsTopologicalGroup A] [TopologicalSpace T] [FiniteDimensional K X] in
theorem split_kernel (op : IsOpen (π.ker : Set A))
    (ct : Continuous (fun z : P => e (i (n z)))) :
    ∀ g, e (i g) ∈ π.ker := by
  let H := π.ker.comap (e.comp i)
  rcases axis_normal H (inferInstance : H.Normal) with cen | full
  · have h0 : n (0:P) = 1 := by
      apply Subtype.ext
      ext j k
      fin_cases j <;> fin_cases k <;> rfl
    have near : ∀ᶠ z in 𝓝 (0:P), e (i (n z)) ∈ π.ker :=
      (op.preimage ct).mem_nhds (by rw [Set.mem_preimage]; simp [h0])
    have punct : ∀ᶠ z in 𝓝[≠] (0:P), z ≠ 0 := self_mem_nhdsWithin
    obtain ⟨z,hz,nz⟩ := ((near.filter_mono nhdsWithin_le_nhds).and punct).exists
    have eq := congrArg (fun g : SL P => g.val 0 0)
      (Subgroup.mem_center_iff.mp (cen (show n z ∈ H from hz)) (weyl P))
    change ((weyl P).val * (n z).val) 0 0 = ((n z).val * (weyl P).val) 0 0 at eq
    simp [n,weyl,Matrix.mul_apply,Fin.sum_univ_two] at eq
    exact (nz eq.symm).elim
  intro g
  change g ∈ H
  rw [full]
  exact Subgroup.mem_top _

variable [CharZero K]

theorem Occurrence.finite_trivial (M : Occurrence Γ π)
    (fin : ∀ U : OpenSubgroup A, Finite (Classes Γ U.toSubgroup))
    (V : OpenSubgroup A) (cp : IsCompact (V : Set A))
    (ap : Approximation e i Δ Γ) (ct : Continuous (fun z : P => e (i (n z))))
    (u : T) : π (e u) = 1 := by
  have op := smooth_open_kernel M.smooth_target
  have kill := split_kernel op ct
  let H : OpenSubgroup A := ⟨π.ker,op⟩
  let U := V ⊓ H
  have := fin U
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl,fix⟩ := M.lift_kernel (U := U.toSubgroup) U.isOpen
    (cp.inter_right H.isClosed) (fun _ h => h.2) x
  have fixed : regular A K (e u) y.val = y.val := by
    funext a
    change y.val (a * e u) = y.val a
    obtain ⟨t,ht⟩ := ap.normal a u
    have lc : IsLocallyConstant (fun s => y.val (e s * a)) := by
      have l := (M.smooth _ y.property).comp_continuous (ap.continuous.mul (continuous_const (y := a)))
      have h : IsLocallyConstant (fun s => y.val (1 * (e s * a))) := l.comp (fun f => f 1)
      simpa only [one_mul] using h
    obtain ⟨z,hz,δ,hδ,g,rfl⟩ := ap.strong.inter_open_nonempty _
      (lc.isOpen_fiber (y.val (e t * a))) ⟨t,rfl⟩
    change y.val (e (δ*i g) * a) = y.val (e t * a) at hz
    obtain ⟨g',hp⟩ := ap.normal_p a g
    rw [← ht,← hz,map_mul,mul_assoc,hp,M.left _ y.property _ (ap.rational δ hδ),fix _ _ (kill g')]
  rw [M.intertwine]
  exact congrArg M.p (Subtype.ext fixed)

end
end ACSP.ClassSet
