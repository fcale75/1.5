import ACSP.CompactGenerators
import ACSP.Siegel

/-!
# Compact averaging for actual symplectic shears

Transport the subgroup to its adelic image. It suffices that the action
is smooth on the original symplectic group. The ambient adelic group
does not enter the topology argument.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Filter Topology
open scoped Matrix

variable {P k V A : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    [Group A] {ψ : P → kˣ} [TopologicalSpace P] [IsTopologicalRing P]
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

theorem trace_smooth (lc : IsLocallyConstant ψ) (M : Mat P) :
    IsLocallyConstant (traceChar add M) := by
  have cb : Continuous (block (I := Fin 3) (P := P)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_subtype_val.comp continuous_subtype_val).matrix_elem (Sum.inl i) (Sum.inr j)
  apply lc.comp_continuous (f := fun a : N (Fin 3) P => trace (M * block a))
  fun_prop

variable (e : N (Fin 3) P ≃* A) (ρ : A →* V ≃ₗ[k] V)

theorem twisted_lc (lc : IsLocallyConstant ψ) (M : Mat P)
    (x : V) (sm : IsLocallyConstant (fun h => ρ (e h) x)) :
    IsLocallyConstant (fun h => Frequency.twist ρ
      ((traceChar add M).comp e.symm.toMonoidHom) (e h) x) := by
  have eq (h) : Frequency.twist ρ ((traceChar add M).comp e.symm.toMonoidHom) (e h) x =
      ((traceChar add M h)⁻¹ : kˣ).val • ρ (e h) x := by
    simp [Frequency.twist]
  simp_rw [eq]
  exact ((trace_smooth add lc M).prodMk sm).comp (fun z => z.1⁻¹.val • z.2)

theorem twisted_period (lc : IsLocallyConstant ψ) (M : Mat P)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (x : V) (sm : IsLocallyConstant (fun h => ρ (e h) x)) (a : A) :
    ∃ n : ℕ, (n : k) ≠ 0 ∧ Frequency.twist ρ
      ((traceChar add M).comp e.symm.toMonoidHom) (a^n) x = x := by
  obtain ⟨h,rfl⟩ := e.surjective a
  have l := twisted_lc add e ρ lc M x sm
  obtain ⟨m,hm⟩ := ((shrink lim h).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp l 1)).exists
  exact ⟨t^m,by rw [Nat.cast_pow]; exact pow_ne_zero _ tk,by
    simpa only [map_pow,map_one,twist_one] using hm⟩

theorem enclose [T2Space P] (lc : IsLocallyConstant ψ) (M : Mat P)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (sm : ∀ x, IsLocallyConstant (fun h => ρ (e h) x))
    (T : Set (Mat P)) (cp : IsCompact T) :
    ∃ H : Subgroup A, (∀ B ∈ T, e ((pairing add).shear B) ∈ H) ∧
      ∀ x, FiniteOrbit (ρ.comp H.subtype)
        (((traceChar add M).comp e.symm.toMonoidHom).comp H.subtype) x := by
  let K := T ∩ {B : Mat P | B.IsSymm}
  have closed : IsClosed {B : Mat P | B.IsSymm} :=
    isClosed_eq (show Continuous (fun B : Mat P => Bᵀ) by fun_prop) continuous_id
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (cp.inter_right closed)
  let u : K → N (Fin 3) P := fun B => n B.val B.property.2
  have cu : Continuous u := continuous_n continuous_subtype_val (fun B => B.property.2)
  let H := Subgroup.closure (Set.range (e ∘ u))
  refine ⟨H,?_,?_⟩
  · intro B h
    by_cases sym : B.IsSymm
    · rw [shear_eq _ _ sym]
      exact Subgroup.subset_closure ⟨⟨B,h,sym⟩,rfl⟩
    · simp [pairing,sym]
  intro x
  have ab (a b : A) : Commute a b := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact (commute a b).map e
  exact on_generators ρ _ x (e ∘ u) ab ((twisted_lc add e ρ lc M x (sm x)).comp_continuous cu)
    (twisted_period add e ρ lc M t tk lim x (sm x))

end ACSP.Sp
