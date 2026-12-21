import ACSP.SimpleCharacters

/-!
# One simple representation with prescribed traces

For two actions on the same finite-dimensional space, simplicity of one
suffices. The trace pairing detects the kernel of the first action on the
group algebra. Hence the second image has at least the same dimension.
This argument works even when the characteristic divides the dimension.
-/
namespace ACSP.SimpleTrace
open Module LinearMap Representation
open scoped MonoidAlgebra
noncomputable section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

theorem full_action {R : Type} [Ring R] [Algebra k R] [Module R V]
    [IsScalarTower k R V] [IsSimpleModule R V] [IsAlgClosed k] :
    Function.Surjective (toModuleEnd k V (S := R)) := by
  classical
  intro a
  let D : End (End R V) V := {
    toFun := a
    map_add' := map_add a
    map_smul' := by
      intro f x
      obtain ⟨c,h⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 f
      rw [← h, Algebra.algebraMap_eq_smul_one]
      exact a.map_smul c x }
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  obtain ⟨r,hr⟩ := jacobson_density D s
  exact ⟨r, (show a = toModuleEnd k V r from
    LinearMap.ext_on hs (fun x hx => hr x hx)).symm⟩

variable (ρ σ : Representation k G V)

omit [FiniteDimensional k V] in
theorem simple_of_full [Nontrivial V] (full : Function.Surjective σ.asAlgebraHom) :
    IsIrreducible σ := by
  apply irreducible
  intro L st nz
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have stable (a : k[G]) : σ.asAlgebraHom a x ∈ L := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of]; exact st g x hx
    | add _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
    | smul c _ ha => rw [map_smul]; exact L.smul_mem c ha
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k ne
  apply top_unique
  intro y _
  obtain ⟨a,ha⟩ := full (φ.smulRight ((φ x)⁻¹ • y))
  have hy := stable a
  rwa [ha,smulRight_apply,smul_inv_smul₀ hφ] at hy

variable [IsAlgClosed k] [IsIrreducible ρ] [Nontrivial V]

theorem simple_of_equal_trace (h : ∀ g, trace k V (ρ g) = trace k V (σ g)) :
    IsIrreducible σ := by
  classical
  have full : Function.Surjective ρ.asAlgebraHom :=
    full_action (k := k) (R := k[G]) (V := ρ.asModule)
  have tr (a : k[G]) : trace k V (ρ.asAlgebraHom a) = trace k V (σ.asAlgebraHom a) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of,asAlgebraHom_of,h]
    | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | smul _ _ ha => rw [map_smul,map_smul,map_smul,map_smul,ha]
  have ker (a : k[G]) (ha : σ.asAlgebraHom a = 0) : ρ.asAlgebraHom a = 0 := by
    apply LinearMap.ext
    intro x
    change ρ.asAlgebraHom a x = 0
    by_contra bad
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k bad
    obtain ⟨b,hb⟩ := full (φ.smulRight x)
    have eq := tr (a * b)
    rw [map_mul ρ.asAlgebraHom,map_mul σ.asAlgebraHom,ha,zero_mul,map_zero,hb,show ρ.asAlgebraHom a * φ.smulRight x =
        φ.smulRight (ρ.asAlgebraHom a x) by
      ext y
      exact map_smul (ρ.asAlgebraHom a) (φ y) x,trace_smulRight] at eq
    exact hφ eq
  let b := finBasis k (End k V)
  choose a ha using fun i => full (b i)
  have li : LinearIndependent k (fun i => σ.asAlgebraHom (a i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have zero := ker (∑ i, c i • a i) (by simpa only [map_sum,map_smul] using hc)
    simp only [map_sum,map_smul,ha] at zero
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c zero
  have : Nonempty (Fin (finrank k (End k V))) := ⟨⟨0,finrank_pos⟩⟩
  have span := li.span_eq_top_of_card_eq_finrank (by simp)
  apply simple_of_full
  apply (LinearMap.range_eq_top (f := σ.asAlgebraHom.toLinearMap)).mp
  apply top_unique
  rw [← span]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨a i,rfl⟩)

theorem of_one_simple (h : ∀ g, trace k V (ρ g) = trace k V (σ g)) :
    ∃ e : V ≃ₗ[k] V, ∀ g y, e (ρ g y) = σ g (e y) := by
  have := simple_of_equal_trace ρ σ h
  exact of_traces ρ σ h

end
end ACSP.SimpleTrace
