import ACSP.SplitRank

/-!
# Integral Levi elements

For every integral matrix X, det(1+t^(n+1) X) is one modulo t.
Compactness of the subring and t^m → 0 imply that t is a nonunit.
-/
namespace ACSP.Sp
open Matrix Shear Frequency Filter Topology
open scoped Matrix

variable {P : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [T2Space P] (O : Subring P) [CompactSpace O]

def integralMatrices (O : Subring P) : Set (Mat P) :=
  Set.range (O.subtype.mapMatrix : Mat O →+* Mat P)

omit [T2Space P] [IsTopologicalRing P] in
theorem integral_compact : IsCompact (integralMatrices O) := by
  let _ : CompactSpace (Mat O) := inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → O))
  apply isCompact_range
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.comp (continuous_id.matrix_elem i j)

theorem nonunit (t : ℕ) (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0)) :
    ¬ IsUnit (t : O) := by
  have op : IsOpen {p : P × O | p.1 * p.2.val ≠ 1} :=
    isOpen_ne_fun (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)) continuous_const
  have sub : ({0} : Set P) ×ˢ (Set.univ : Set O) ⊆ {p : P × O | p.1 * p.2.val ≠ 1} := by
    rintro ⟨u,v⟩ ⟨(rfl : u = 0),_⟩
    simp
  obtain ⟨U,T,ou,_,z,all,avoid⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ op sub
  obtain ⟨m,hm⟩ := (lim.eventually (ou.eventually_mem (z (Set.mem_singleton _)))).exists
  intro unit
  obtain ⟨v,hv⟩ := (unit.pow m).exists_right_inv
  apply avoid (show ((t:P)^m,v) ∈ U ×ˢ T from ⟨hm,all (Set.mem_univ _)⟩)
  simpa using congrArg O.subtype hv

private theorem map_power {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (t : ℕ) (n : ℕ) (X : Mat A) :
    f.mapMatrix (1 + (t : A)^(n+1) • X) = 1 + (t : B)^(n+1) • f.mapMatrix X := by
  rw [map_add,map_one]
  congr 1
  ext i j
  change f ((t : A)^(n+1) * X i j) = (t : B)^(n+1) * f (X i j)
  rw [map_mul,map_pow,map_natCast]

theorem integral_units (t : ℕ) (lim : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (n : ℕ) (X : Mat P) (hx : X ∈ integralMatrices O) : IsUnit (g (t : P) n X) := by
  obtain ⟨Y,rfl⟩ := hx
  let A := (1 : Mat O) + (t : O)^(n+1) • Y
  have h : O.subtype.mapMatrix A = g (t : P) n (O.subtype.mapMatrix Y) :=
    map_power O.subtype t n Y
  rw [← h,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
  intro bad
  have z : A.det = 0 := Subtype.ext bad
  let I := Ideal.span ({(t : O)} : Set O)
  let q := Ideal.Quotient.mk I
  have tq : (t : O ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have e : q.mapMatrix A = 1 := by
    unfold A
    rw [map_power,tq,zero_pow (Nat.succ_ne_zero n),zero_smul,add_zero]
  have one : q 1 = 0 := by rw [map_one,← Matrix.det_one (n := Fin 3),← e,← RingHom.map_det,z,map_zero]
  exact nonunit O t lim (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp one)))

end ACSP.Sp
