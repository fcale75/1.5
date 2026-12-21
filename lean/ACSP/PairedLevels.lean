import ACSP.ClassicalForms
import ACSP.AwayFromLevel

/-!
# From the prescribed products to Galois representations

The local choices at the prescribed places and at the spare
place are made once. The compact levels and classical eigenbases
are then allowed to depend on the depths.
-/
namespace ACSP.Balls
open NumberField ClassSet Sp.Line Matrix OddDivision Picard Filter TwoLines
open scoped Matrix
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A}
    {frob : Q → G} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {Y : J → Type} [∀ l, Group (Y l)]
variable {W Z : Submodule k (T → k)} {j : K →* T} {supp : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {t : J}
    {D : ∀ q, Local k T (P q)} {good : Set Q} {R : Subgroup G}
    {loc : ∀ l, Y l →* G} {wild : ∀ l, Subgroup (Y l)}



variable {θ : T ≃* T} {f : ℕ} {s : N →* A}
    {M : (G →* GL (Fin 2) k) → Prop}
    {ε : TwoLines.Quadratic G} {C : Counting Q} {S : Set Q}

structure SplitSet (j : K →* T) (supp : Subgroup T) (v : J → OddPlace T k Δ)
    (W : Submodule k (T → k)) (θ : T ≃* T) (f : ℕ) where
  matrices : ∀ l, (v l).MatrixAt θ
  comm : ∀ l n, l ≠ n → ∀ g h, Commute ((v l).i g) ((v n).i h)
  inside : ∀ l g, (v l).i g ∈ supp
  central : ∀ a ∈ supp, ∀ g, Commute (j g) a
  pres : ∀ a ∈ supp, θ.symm a ∈ supp
  sph : ∀ l, (v l).Spherical W.subtype
  prime : ∀ l, (Fintype.card (v l).F).Prime
  units : ∀ l x, (v l).red x ≠ 0 → IsUnit x
  zero : ∀ l, (v l).red ⟨_,(v l).int⟩ = 0
  odd : ∀ l, (2:(v l).F) ≠ 0
  sign : ∀ l, (v l).i (minusId _) ∈ j.range
  split : ∀ l, ∃ u : (v l).F, u ≠ 0 ∧
    -(((2^f : ℕ):(v l).F) * (v l).red (matrices l).a.val) = u^2
  H : Type
  [group : Group H]
  i : H →* T
  strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g}
  spare : ∀ g, i g ∈ supp
  other : ∀ l g h, Commute ((v l).i g) (i h)

variable {F : Type} [Field F] [NumberField F] {δ : Fˣ →* N}
    {E : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → Type}
    [∀ q, NontriviallyNormedField (E q)] [∀ q, CharZero (E q)] [∀ q, CompleteSpace (E q)]
    {π : ∀ q, N →* (E q)ˣ} {B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    [IsTopologicalGroup T]

structure DefiniteLevels (e : T →* A) (ν : A →* N) (Γ : Subgroup A) (Δ : Subgroup T)
    (δ : Fˣ →* N) (s : N →* A) (π : ∀ q, N →* (E q)ˣ)
    (B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : K →* T) (supp : Subgroup T) (v : J → OddPlace T k Δ) (t : J)
    (W Z : Submodule k (T → k)) (frob : Q → G) (D : ∀ q, Local k T (P q))
    (R : Subgroup G) (loc : ∀ l, Y l →* G) (wild : ∀ l, Subgroup (Y l))
    (M : (G →* GL (Fin 2) k) → Prop) where
  kernel : NormKernel ν Γ Δ e
  scalars : Scalars ν Γ δ s
  norm : NormPlaces ν δ π B
  closed : IsClosed (ν.ker : Set A)
  bounded : ∀ x, (∀ q, norm.val q x = 1) → s x ∈ kernel.K
  family : (J → ℕ) → Set (Subgroup A)
  product : ∀ m, LimitingLevel kernel π B (family m) j supp v m W Z
  classical : ∀ m, ∀ V ∈ family m, Nonempty (Forms e s Γ Δ V v t m frob D R loc wild M)

theorem Paired.unbounded [Finite J] [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    (pair : Paired j W Z) (le : W ≤ functions k Δ) (lz : Z ≤ functions k Δ)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun a => w (θ a)^(2^f : ℕ))
    (L : SplitSet j supp v W θ f)
    (ch : C.Chebotarev frob) (sep : Separates ε R loc)
    (many : C.Positive (Pairs D θ f W Z ∩ S))
    (apart : ∀ᶠ q in cofinite, ∀ a ∈ supp, ∀ g, Commute ((D q).i g) a)
    {Q₀ : Set Q} (fin : Q₀ᶜ.Finite)
    (levels : DefiniteLevels e ν Γ Δ δ s π B j supp v t W Z (fun q : Q₀ => frob q.val)
      (fun q : Q₀ => D q.val) R loc wild M) :
    TwoLines.Unbounded ε R (loc t) (wild t) M := by
  let _ := L.group
  have make := pair.prescribed le lz v L.matrices L.comm supp L.inside L.central L.pres
    (2^f) (iterateFrobeniusEquiv k 2 f) (fun _ => rfl) tw L.sph L.odd L.split
    L.strong L.spare L.other
  have pos : (C.restrict Q₀).Positive
      (Pairs (fun q : Q₀ => D q.val) θ f W Z ∩ (Subtype.val ⁻¹' S)) := many.restrict fin
  apply Balls.unbounded (e := e) (ν := ν) (Γ := Γ) (wild := wild)
    L.prime (ch.restrict Q₀) sep t pos ((Counting.cofinite_restrict Q₀).eventually apart) make
  intro good _ _ m z h
  obtain ⟨V,hV,_,rfl,op,lev,per⟩ := h.level levels.kernel levels.scalars levels.norm
    levels.closed levels.bounded L.units L.zero L.odd L.sign (levels.product m)
  obtain ⟨forms⟩ := levels.classical m V hV
  exact forms.classical levels.scalars.central L.units L.zero L.odd op lev per good

end
end ACSP.Balls
