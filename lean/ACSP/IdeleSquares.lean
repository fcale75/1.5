import ACSP.IdeleTopology
import ACSP.ChevalleyUnits
import ACSP.NormPlaces

/-! # Integral ideles with local square conditions -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology ClassSet TwoLines
open scoped NumberField.AdeleRing Valued
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

def component (v : Pl) : Adˣ →* (v.adicCompletion F)ˣ :=
  Units.map (RestrictedProduct.evalMonoidHom (fun w : Pl => w.adicCompletion F)
    (B := fun w => w.adicCompletionIntegers F) (𝓕 := cofinite) v)

theorem component_val (v : Pl) (x : Adˣ) : (component v x).val = x.val v := rfl

theorem open_square (v : Pl) : IsOpen {x : Adˣ | IsSquare (component v x)} := by
  have : CharZero (v.adicCompletion F) :=
    (RingHom.charZero_iff (algebraMap F (v.adicCompletion F)).injective).mp inferInstance
  exact open_squares (component v) (eval_continuous v)

def testGroup (S : Set Pl) : Subgroup Adˣ where
  carrier := {x | x ∈ (integral F).units ∧ ∀ v ∈ S, IsSquare (component v x)}
  one_mem' := ⟨(integral F).units.one_mem,fun v _ => by rw [map_one]; exact IsSquare.one⟩
  mul_mem' := fun {x y} hx hy => ⟨(integral F).units.mul_mem hx.1 hy.1,fun v h => by
    rw [map_mul]
    exact (hx.2 v h).mul (hy.2 v h)⟩
  inv_mem' := fun {x} hx => ⟨(integral F).units.inv_mem hx.1,fun v h => by
    rw [map_inv]
    exact (hx.2 v h).inv⟩

theorem test_open {S : Set Pl} (fin : S.Finite) : IsOpen (testGroup S : Set Adˣ) := by
  have eq : (testGroup S : Set Adˣ) = ((integral F).units : Set Adˣ) ∩
      ⋂ v ∈ S, {x | IsSquare (component v x)} := by
    ext x
    change (x ∈ ((integral F).units : Set Adˣ) ∧ ∀ v ∈ S, IsSquare (component v x)) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [eq]
  exact (open_units F).inter (fin.isOpen_biInter fun v _ => open_square v)

def localization (v : Pl) : Fˣ →* (v.adicCompletion F)ˣ :=
  (component v).comp (data F).δ

theorem rational_square {S : Set Pl} (tests : SquareTests localization S)
    {a : Fˣ} (h : (data F).δ a ∈ (powMonoidHom 2 : Adˣ →* Adˣ).range ⊔ testGroup S) :
    IsSquare a := by
  let H : IntegralNorm (MonoidHom.id Adˣ) (testGroup S) (data F).δ component S :=
    ⟨val,agrees,fun x hx => (units_iff x).mp hx.1,tests,fun _ h => h.2⟩
  let Z : Scalars (MonoidHom.id Adˣ) (data F).δ.range (data F).δ (powMonoidHom 2) :=
    ⟨fun _ _ => Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _),fun _ => rfl,
      fun _ h => h,fun a => ⟨a^2,map_pow _ _ _⟩⟩
  exact H.square Z h rfl

end
end ACSP.FiniteIdeles
