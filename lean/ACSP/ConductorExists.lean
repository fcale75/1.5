import ACSP.ResidueCharacter

/-!
# A character of conductor the ring of integers

The residue field is prime of order t. On π⁻¹ O use the faithful
residue character. If z is outside O then z⁻¹ is in the maximal
ideal, so zO contains π⁻¹. This proves the exact conductor.
-/
namespace ACSP.Picard
open Filter Topology
universe u
variable {P k : Type u} [Field P] [Field k] [TopologicalSpace P]
    [IsTopologicalRing P] [T2Space P] {O : Subring P} [CompactSpace O]
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)

include val in
theorem integral_near_zero : (O : Set P) ∈ 𝓝 0 := by
  have op : IsOpen {p : P × O | p.1 * p.2.val ≠ 1} :=
    isOpen_ne_fun (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)) continuous_const
  have sub : ({0} : Set P) ×ˢ (Set.univ : Set O) ⊆ {p : P × O | p.1 * p.2.val ≠ 1} := by
    rintro ⟨x,y⟩ ⟨(rfl : x = 0),_⟩
    simp
  obtain ⟨U,T,ou,_,z,all,avoid⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ op sub
  apply mem_of_superset (ou.mem_nhds (z (Set.mem_singleton _)))
  intro x hx
  by_cases zero : x = 0
  · rw [zero]; exact O.zero_mem
  rcases val x with h|h
  · exact h
  exact (avoid (show (x,⟨x⁻¹,h⟩) ∈ U ×ˢ T from ⟨hx,all (Set.mem_univ _)⟩)
    (mul_inv_cancel₀ zero)).elim

variable {π : O} {t : ℕ} [Fact t.Prime] {r : O →+* ZMod t}
    (units : ∀ a, r a ≠ 0 → IsUnit a) (kernel : ∀ a, r a = 0 → π ∣ a)

omit [TopologicalSpace P] [IsTopologicalRing P] [T2Space P] [CompactSpace O] in
include val units kernel in
theorem contains_inverse (nz : π.val ≠ 0) {z : P} (out : z ∉ O) :
    ∃ a : O, z * a.val = π.val⁻¹ := by
  have z0 : z ≠ 0 := by rintro rfl; exact out O.zero_mem
  let b : O := ⟨z⁻¹,(val z).resolve_left out⟩
  have zero : r b = 0 := by
    by_contra nonzero
    obtain ⟨a,eq⟩ := (units _ nonzero).exists_right_inv
    have eq' : z⁻¹ * a.val = 1 := congrArg Subtype.val eq
    have e : a.val = z := by
      rw [← mul_one z,← eq',mul_inv_cancel_left₀ z0]
    exact out (e ▸ a.property)
  obtain ⟨a,eq⟩ := kernel _ zero
  have e : z⁻¹ = π.val * a.val := congrArg Subtype.val eq
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel₀ nz,mul_left_comm,← e,mul_inv_cancel₀ z0]

variable [IsAlgClosed k]

include val units kernel in
theorem conductor_for (nz : π.val ≠ 0) (red : r π = 0)
    (χ : ZMod t →+ Additive kˣ) (inj : Function.Injective χ) :
    ∃ ψ : P → kˣ, Conductor π r ψ (fun x => (χ x).toMul) := by
  obtain ⟨f,ext⟩ := extend_character nz r χ
  let ψ := fun x => (f x).toMul
  let ψ₀ := fun x => (χ x).toMul
  have add (x y) : ψ (x+y) = ψ x * ψ y := by unfold ψ; rw [map_add]; rfl
  have nt : ψ₀ 1 ≠ 1 := by
    intro eq
    exact one_ne_zero (inj (show χ 1 = χ 0 by rw [map_zero]; exact Additive.toMul.injective eq))
  have ind (x : O) : ψ (π.val⁻¹ * x.val) = ψ₀ (r x) := congrArg Additive.toMul (ext x)
  have trivial (x : P) (hx : x ∈ O) : ψ x = 1 := by
    have z := ind (π * ⟨x,hx⟩)
    rw [Subring.coe_mul,inv_mul_cancel_left₀ nz,map_mul,red,zero_mul] at z
    exact z.trans (congrArg Additive.toMul (map_zero χ))
  refine ⟨ψ,nz,red,units,kernel,?_,add,trivial,?_,ind,?_,1,nt⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have c : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using (show Continuous (fun y : P => y-x) from
        continuous_id.sub continuous_const).tendsto x
    filter_upwards [c (integral_near_zero val)] with y hy
    rw [← sub_add_cancel y x,add,trivial _ hy,one_mul]
  · intro z h
    by_contra out
    obtain ⟨a,eq⟩ := contains_inverse val units kernel nz out
    have h1 := ind 1
    rw [Subring.coe_one,mul_one,map_one,← eq,h] at h1
    exact nt h1.symm
  intro x y
  rw [map_add]
  rfl

include val units kernel in
theorem conductor_exists (nz : π.val ≠ 0) (red : r π = 0) (tk : (t:k) ≠ 0) :
    ∃ (ψ : P → kˣ) (ψ₀ : ZMod t → kˣ), Conductor π r ψ ψ₀ := by
  obtain ⟨χ,inj⟩ := faithful_residue t tk
  obtain ⟨ψ,h⟩ := conductor_for val units kernel nz red χ inj
  exact ⟨ψ,_,h⟩

variable {ψ : P → kˣ} {ψ₀ : ZMod t → kˣ}

def Conductor.characterData (H : Conductor π r ψ ψ₀)
    (valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (lim : Tendsto (fun n : ℕ => π.val ^ n) atTop (𝓝 0)) : Sp.CharacterData ψ where
  add := H.add
  lc := H.smooth
  nt := by
    obtain ⟨a,ha⟩ := H.nt
    refine ⟨π.val⁻¹ * ((a.val : O) : P),?_⟩
    rw [H.induce,map_natCast,ZMod.natCast_zmod_val]
    exact ha
  O := O
  compact := inferInstance
  valuation := valuation
  conductor := H.conductor
  t := π.val
  nz := H.nz
  lim := lim

end ACSP.Picard

