import ACSP.OddPlaneInversions

/-! # Choosing the auxiliary places from an unbounded set -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Auxiliary OddDivision
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

/-- Every embedding above the chosen prime gives a place in the set. -/
def UnboundedPlaces (S : Pl → Prop) : Prop :=
  ∀ b : ℕ, ∃ (t : ℕ) (_ : Fact t.Prime), b < t ∧ SplitAt F t ∧
    ∃ v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t], (∀ i, (v i).σ = i.toRingHom) ∧
      ∀ i, S (v i).prime

variable {B} {S S' : HeightOneSpectrum (𝓞 F) → Prop}

theorem UnboundedPlaces.mono (unb : UnboundedPlaces B S) (h : ∀ v, S v → S' v) :
    UnboundedPlaces B S' := by
  intro b
  obtain ⟨t,pt,gt,st,v,hv,m⟩ := unb b
  exact ⟨t,pt,gt,st,v,hv,fun i => h _ (m i)⟩

theorem UnboundedPlaces.one (unb : UnboundedPlaces B S) (b : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), b < t ∧ SplitAt F t ∧ ∃ x : Place B ℚ_[t], S x.prime := by
  obtain ⟨t,pt,gt,st,v,hv,m⟩ := unb b
  obtain ⟨i⟩ : Nonempty (F →ₐ[ℚ] ℚ_[t]) :=
    Fintype.card_pos_iff.mp (by rw [st.count]; exact Module.finrank_pos)
  exact ⟨t,pt,gt,st,v i,m i⟩

variable (B)
local instance : Fact (∀ r : F, r^2 ≠ B.a + 0*r) := B.field_condition
local notation "E" => QuadraticAlgebra F B.a 0
local instance : NumberField E := NumberField.of_module_finite F E

theorem unbounded_of_cm
    (h : ∀ b : ℕ, ∃ (t : ℕ) (_ : Fact t.Prime), b < t ∧ SplitAt E t ∧
      ∀ i : F →ₐ[ℚ] ℚ_[t], S (EmbeddingPrime.place i.toRingHom)) : UnboundedPlaces B S := by
  intro b
  obtain ⟨t,pt,gt,st,mem⟩ := h b
  choose r hr using root_at st
  have nz (i : F →ₐ[ℚ] ℚ_[t]) : r i ≠ 0 := by
    intro e
    exact (map_ne_zero i).mpr B.first_ne ((hr i).symm.trans (by rw [e]; norm_num))
  exact ⟨t,pt,gt,st.subfield (IsScalarTower.toAlgHom ℚ F E),
    fun i => ⟨i.toRingHom,r i,hr i,nz i,(map_ne_zero i).mpr B.second_ne⟩,fun _ => rfl,mem⟩

theorem unbounded_of_eventual
    (h : ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → SplitAt F t →
      ∀ x : Place B ℚ_[t], S x.prime) : UnboundedPlaces B S := by
  obtain ⟨b,hb⟩ := h
  intro c
  obtain ⟨t,pt,gt,_,_,st,_,v,hv⟩ := B.places 2 (max b c)
  exact ⟨t,pt,(max_lt_iff.mp gt).2,st,v,hv,fun i => hb t (max_lt_iff.mp gt).1 st (v i)⟩

end
end ACSP.Arithmetic

