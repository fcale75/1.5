import ACSP.CompactClasses

/-!
# Levels on the definite quaternion group

The first level is chosen using only compactness and the topology
away from the split place. The second uses the indicated consequence
of Chevalley's theorem. Its exponent is twice the exponent needed
for scalar units, since the reduced norm of a scalar is its square.
-/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Topology Filter
open scoped Matrix
noncomputable section
variable {T A N P k : Type} [Group T] [TopologicalSpace T] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup N] [Field P] [Field k]
    {ν : A →* N} {Γ : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {O : Subring P} {c d : Pˣ} {i : SL P →* T} {ε : A → Bool}

structure NormKernel (ν : A →* N) (Γ : Subgroup A) (Δ : Subgroup T) (e : T →* A) where
  emb : IsEmbedding e
  kernel : e.range = ν.ker
  points : Γ.comap e = Δ
  classes : CompactClasses Δ
  K : Subgroup A
  [compact : CompactSpace K]
  central : K ≤ Subgroup.center A

attribute [instance] NormKernel.compact

structure SplitLevels (O : Subring P) (C : NormKernel ν Γ Δ e)
    (i : SL P →* T) (c d : Pˣ) (ε : A → Bool) where
  π : A →* GL (Fin 2) P
  j : GL (Fin 2) P →* A
  atSL : ∀ g, j (SpecialLinearGroup.toGL (twist c g)) = e (i g)
  one : ∀ t, (π (e t)).val.det = 1
  good : Set (OpenSubgroup A)
  full : ∀ V ∈ good, FullAt O e i c d ε V.toSubgroup π
  away : ∀ B ∈ 𝓝 (1:A), ∃ V ∈ good, ∀ x ∈ V, x * (j (π x))⁻¹ ∈ B
  units : ∀ V ∈ good, ∀ n : ℕ, n ≠ 0 →
    ∃ U ∈ good, U ≤ V ∧ ∀ y ∈ Γ.map ν, y ∈ U.toSubgroup.map ν →
      ∃ z ∈ C.K, z ∈ Γ ∧ y = (ν z)^n

namespace SplitLevels
variable {C : NormKernel ν Γ Δ e} (L : SplitLevels O C i c d ε)

omit [IsTopologicalGroup A] in
theorem coarse [IsLocalRing O] (W : Subgroup T) (op : IsOpen (W : Set T))
    (fix : ∀ g ∈ Line.integral O c, i g ∈ W) :
    ∃ V ∈ L.good, ∀ x ∈ V, ν x = 1 → ∃ t ∈ W, e t = x := by
  have near := op.mem_nhds W.one_mem
  rw [C.emb.isInducing.nhds_eq_comap,map_one,mem_comap] at near
  obtain ⟨B,hB,sub⟩ := near
  obtain ⟨V,hV,small⟩ := L.away B hB
  refine ⟨V,hV,?_⟩
  intro x hx norm
  obtain ⟨t,rfl⟩ := (show x ∈ e.range by rw [C.kernel]; exact norm)
  let b : SL P := ⟨(L.π (e t)).val,L.one t⟩
  obtain ⟨g,hg⟩ := (twist c).surjective b
  have mem : g ∈ Line.integral O c := by
    rw [integral_iff,hg]
    exact (L.full V hV).integral _ hx
  have eq : SpecialLinearGroup.toGL (twist c g) = L.π (e t) :=
    Units.ext (congrArg Subtype.val hg)
  have u : t * (i g)⁻¹ ∈ W := by
    apply sub
    change e (t*(i g)⁻¹) ∈ B
    rw [map_mul,map_inv,← L.atSL,eq]
    exact small _ hx
  exact ⟨t,by simpa using W.mul_mem u (fix g mem),rfl⟩

theorem fine (W : Subgroup T) (V : OpenSubgroup A) (hV : V ∈ L.good)
    (coarse : ∀ x ∈ V, ν x = 1 → ∃ t ∈ W, e t = x) :
    ∃ U ∈ L.good, Level e ν Γ U.toSubgroup V.toSubgroup Δ W := by
  obtain ⟨n,nz,pow⟩ := scalar_exponent C.K C.central V
  obtain ⟨U,hU,sub,bound⟩ := L.units V hV n nz
  refine ⟨U,hU,C.emb.injective,?_,?_,coarse,sub,?_⟩
  · intro t
    exact MonoidHom.mem_ker.mp (C.kernel ▸ (show e t ∈ e.range from ⟨t,rfl⟩))
  · intro a h norm
    obtain ⟨t,rfl⟩ := (show a ∈ e.range by rw [C.kernel]; exact norm)
    exact ⟨t,by rw [← C.points]; exact h,rfl⟩
  intro a ha u hu norm
  have eq : ν u⁻¹ = ν a := by rw [map_inv,← eq_inv_of_mul_eq_one_left norm]
  obtain ⟨z,hz,hγ,equ⟩ := bound (ν a) ⟨a,ha,rfl⟩ ⟨u⁻¹,U.inv_mem hu,eq⟩
  exact ⟨z^n,Subgroup.pow_mem _ (C.central hz) n,Γ.pow_mem hγ n,pow z hz,by rw [map_pow,equ]⟩

theorem levels [IsLocalRing O] [IsTopologicalGroup T] (u : T)
    (ap : Approximation e i Δ Γ)
    (arith : ∀ U ∈ L.good, Arithmetic k e i u Γ U.toSubgroup ε) :
    Levels k ν e i u Γ Δ (Line.integral O c) ε (signs d) := by
  intro b lc rat fix
  obtain ⟨V,hV,co⟩ := L.coarse (periods b) (C.classes.open_periods lc rat) fix
  obtain ⟨U,hU,lev⟩ := L.fine _ V hV co
  exact ⟨periods b,V.toSubgroup,U.toSubgroup,fun _ h => h,lev,U.isOpen,
    (L.full U hU).conjugations ap,arith U hU⟩

end SplitLevels
end
end ACSP.ClassSet
