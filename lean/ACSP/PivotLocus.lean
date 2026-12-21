import ACSP.PivotCompact
import ACSP.PrincipalSupport

/-! # Closed subsets cut out by lower left rectangles of zeros -/
namespace ACSP.Picard.Sim.Pivot
open Matrix Principal
open scoped Matrix Classical
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Field k]
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I

def Locus (S : Set G) : Prop :=
  IsClosed S ∧ ∀ h : G, (∀ i, (blockMap i h).IsUpperTriangular) →
    ∀ g ∈ S, h * g ∈ S ∧ g * h ∈ S

def rect (v : I) (a b : Fin 3) : Set G :=
  {g | ∀ i j, b ≤ i → j ≤ a → blockMap v g i j = 0}

theorem Locus.inter {S T : Set G} (hs : Locus S) (ht : Locus T) : Locus (S ∩ T) := by
  refine ⟨hs.1.inter ht.1,fun h hh g hg => ?_⟩
  obtain ⟨l,r⟩ := hs.2 h hh g hg.1
  obtain ⟨l',r'⟩ := ht.2 h hh g hg.2
  exact ⟨⟨l,l'⟩,⟨r,r'⟩⟩

theorem rect_locus (v : I) (a b : Fin 3) : Locus (rect (t := t) v a b) := by
  constructor
  · have eq : rect (t := t) v a b =
        ⋂ i, ⋂ j, ⋂ (_ : b ≤ i), ⋂ (_ : j ≤ a), {g : G | blockMap v g i j = 0} := by
      ext g
      simp only [rect,Set.mem_ofPred_eq,Set.mem_iInter]
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq ((block_cont v).matrix_elem i j) continuous_const
  intro h hh g hg
  constructor
  · intro i j bi ja
    rw [map_mul,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    rcases lt_or_ge z i with lt|le
    · rw [hh v lt,zero_mul]
    rw [hg z j (bi.trans le) ja,mul_zero]
  intro i j bi ja
  rw [map_mul,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  rcases lt_or_ge j z with lt|le
  · rw [hh v lt,mul_zero]
  rw [hg i z bi (le.trans ja),zero_mul]

theorem Locus.both {S : Set G} (hs : Locus S)
    (u : G) (hu : u ∈ upper F I) (d : Torus F I) (g : G) :
    (u * diag d * g ∈ S → g ∈ S) ∧ (g * (diag d * u) ∈ S ↔ g ∈ S) := by
  have tri (z : G) (hz : z ∈ upper F I) (w : Torus F I) (h : G) (hh : h ∈ S) :
      z * (diag w * h) ∈ S ∧ h * diag w * z ∈ S := by
    have ht : ∀ i, (blockMap i (diag w)).IsUpperTriangular :=
      fun i => blockTriangular_diagonal (fun j => (w.2 i j).val)
    have uz : ∀ i, (blockMap i z).IsUpperTriangular :=
      fun i => ((mem_upper.mp hz).2 i).1
    obtain ⟨l,r⟩ := hs.2 _ ht _ hh
    exact ⟨(hs.2 _ uz _ l).1,(hs.2 _ uz _ r).2⟩
  have rev (h) (hh : h ∈ S) : u⁻¹ * h ∈ S ∧ h * u⁻¹ ∈ S := by
    simpa using tri u⁻¹ ((upper F I).inv_mem hu) 1 h hh
  constructor
  · intro h
    have l := (rev _ h).1
    rw [mul_assoc,inv_mul_cancel_left] at l
    simpa using (tri 1 (upper F I).one_mem d⁻¹ _ l).1
  constructor
  · intro h
    have r := (rev _ h).2
    rw [← mul_assoc g,mul_inv_cancel_right] at r
    simpa using (tri 1 (upper F I).one_mem d⁻¹ _ r).2
  exact fun h => by rw [← mul_assoc]; exact (tri _ hu _ _ h).2

variable [Fintype I] {χ : Torus ℚ_[t] I →* kˣ}
    (l : space (upper ℚ_[t] I) diag χ →ₗ[k] k) (tk : (t:k) ≠ 0)
    (law : covariant l) (m : ℕ) (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m))

include tk law dist in
theorem restrict_pivot {S : Set G} (hs : Locus S) (prev : supported l S)
    (v : I) (a b : Fin 3) (ltab : a < b)
    (row : ∀ g ∈ S, ∀ j, j < a → blockMap v g b j = 0)
    (col : ∀ g ∈ S, ∀ i, b < i → blockMap v g i a = 0) :
    supported l (S ∩ rect v a b) := by
  intro f hf
  let C := (K t I ∩ S) ∩ {g | f.val g ≠ 0}
  have lc : IsLocallyConstant f.val := by
    have h : IsLocallyConstant (fun g => f.val (1*g)) := f.property.1.comp (fun z => z 1)
    simpa only [one_mul] using h
  have cp : IsCompact C := ((data t I m).compact.inter_right hs.1).inter_right
    (lc.isOpen_fiber 0).isClosed_compl
  have nz : ∀ g ∈ C, blockMap v g b a ≠ 0 := by
    intro g hg e
    apply hg.2
    refine hf g ⟨hg.1.2,fun i j bi ja => ?_⟩
    rcases bi.eq_or_lt with rfl|lt
    · rcases ja.eq_or_lt with rfl|lt
      · exact e
      exact row g hg.1.2 _ lt
    rcases ja.eq_or_lt with rfl|jl
    · exact col g hg.1.2 _ lt
    exact False.elim (by omega)
  obtain ⟨d,hd⟩ := uniform_group v a b m cp nz
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  let _ : CompactSpace (P t I 0) := compact (invertible t 0)
  let _ : TotallyDisconnectedSpace (P t I 0) := disconnected (invertible t 0)
  let j := (MulAut.conj d⁻¹).toMonoidHom.comp (P t I 0).subtype
  have ct : Continuous j := by
    change Continuous (fun y : P t I 0 => d⁻¹ * y.val * (d⁻¹)⁻¹)
    fun_prop
  apply remove_stratum l (data t I m).iw (fun u hu t g => (hs.both u hu t g).1)
    (fun u hu t g => (hs.both u hu t g).2) law prev j ct
    (orders (invertible t 0) tk (padic_lim t)) f _ _ (dist v a b ltab.ne)
  intro g gk gs gf
  have gc : g ∈ C := ⟨⟨gk,gs⟩,gf⟩
  obtain ⟨u,hu,z,hz,h,atv,off⟩ := translations (t := t) a b m v g (nz _ gc) (row _ gs) (col _ gs)
  let A := diag (direction F m v a (1:ZMod t)) * u
  have one : A.1 = 1 := by simp [A,diag,direction,(mem_upper.mp hu).1]
  let p : P t I 0 := ⟨_,hd g gc A one atv off⟩
  have eq : j p = A := by
    change d⁻¹ * (d * A * d⁻¹) * (d⁻¹)⁻¹ = _
    group
  exact ⟨p,⟨u,hu,eq⟩,z,hz,by rw [eq]; exact h⟩

end
end ACSP.Picard.Sim.Pivot
