import Mathlib

/-!
# Goldbach_Unificado_limpio.lean — archivo único (4 módulos, 4 espacios de nombres)

Unión de:
  * Goldbach_All_Papers_17.lean           → GoldbachAnderson, StechkinUniversal, CorpusAudit
  * Goldbach_Support_Certificates_18.lean → SupportCert (ocho intervalos, Kakeya, λ_p)

Los módulos viven en espacios de nombres distintos y no hay `open` global.
SupportCert va envuelto en una `section` para que sus `set_option` no se filtren.
Un solo `import Mathlib`. Sin sorry / admit / axiom / unsafe / native_decide.
Versión limpia: sin ramas de respaldo `first | … | …` y sin `push_neg` deprecado.
`maxRecDepth` se sube globalmente desde CorpusAudit; `maxHeartbeats` solo dentro de SupportCert.
-/

/-!
# Goldbach_Anderson_Master_v3.lean
Núcleo formal consolidado ampliado — Ibar Federico Anderson
8 familias / 42 documentos leídos + 1 artículo con revisión por pares

REGLA DE HONESTIDAD (§0):
* NO hay `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`.
* Lo no demostrado se declara como `def ... : Prop` (OBJETIVO), nunca `theorem`.
* Lean no descarga PDFs: las URLs son trazabilidad, no evidencia.
* Los certificados racionales son teoremas de aritmética exacta, NO cotas
  sobre productos de Euler infinitos (éstos quedan como objetivos).

ENTORNO OBJETIVO: lean4web, Mathlib v4.33.0 (diseño).
VERIFICADO: lean4web, Stable Release (Lean 4.37.1 con Mathlib), 20/12/2026 — archivo completo,
152 mensajes, sin errores; todo depende a lo sumo de propext, Classical.choice, Quot.sound.
* `import Mathlib` único.
* `Finset.sum s f` / `Finset.prod s f` explícitos (sin notación ∑/∏).
* Sin `Real.toNat`, sin `div_lt_iff`, sin `if_pos`/`if_neg`.
* Subconjuntos de filter vía `Finset.filter_subset`.
* `split_ifs` para condicionales.

INVENTARIO ACTUALIZADO (42 docs; [C] = canónica):
202604.0599 (14): v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v15[C]
202603.0717 (10): v1 v2 v3 v4 v5 v6 v7 v8 v9 v10[C]
202607.2077 (10): v1 v2 v3 v4 v5 v6 v7 v8 v9 v10[C]
202605.0035 (3):  v1 v2 v3[C]  (+ versión de revista IJPRA)
202605.0735 (1):  v1[C]
202605.1753 (1):  v1[C]
202606.0567 (1):  v1[C]
202610.0437 (2):  v1 v2[C]
Hueco real: 202604.0599 v13 (no expuesto públicamente).
-/

namespace GoldbachAnderson

/-! ================================================================
    1. FUNDAMENTOS ARITMÉTICOS
================================================================ -/

def IsEven (n : ℕ) : Prop := n % 2 = 0
def IsOddNat (n : ℕ) : Prop := n % 2 = 1

theorem not_even_iff_odd (n : ℕ) : ¬ IsEven n ↔ IsOddNat n := by
  simp only [IsEven, IsOddNat]
  have h : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  omega

theorem even_or_odd (n : ℕ) : IsEven n ∨ IsOddNat n := by
  simp only [IsEven, IsOddNat]
  have h : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  omega

theorem even_add_odd_is_odd {m n : ℕ} (hm : IsEven m) (hn : IsOddNat n) :
    IsOddNat (m + n) := by
  simp only [IsEven, IsOddNat] at *
  omega

def SameResidue (a b q : ℕ) : Prop := 0 < q ∧ a % q = b % q

theorem sameResidue_refl (a q : ℕ) (hq : 0 < q) : SameResidue a a q := ⟨hq, rfl⟩
theorem sameResidue_symm {a b q : ℕ} (h : SameResidue a b q) :
    SameResidue b a q := ⟨h.1, h.2.symm⟩
theorem sameResidue_trans {a b c q : ℕ}
    (hab : SameResidue a b q) (hbc : SameResidue b c q) :
    SameResidue a c q := ⟨hab.1, hab.2.trans hbc.2⟩

theorem mod_of_dvd (x q ℓ : ℕ) (hℓq : ℓ ∣ q) : (x % q) % ℓ = x % ℓ :=
  Nat.mod_mod_of_dvd x hℓq

def IsPowerOfTwoModulus (q : ℕ) : Prop := ∃ k : ℕ, q = 2 ^ k

theorem powerOfTwo_pos {q : ℕ} (h : IsPowerOfTwoModulus q) : 0 < q := by
  obtain ⟨k, rfl⟩ := h
  positivity

theorem odd_prime_not_dvd_pow_two (ℓ k : ℕ) (hℓ : Nat.Prime ℓ)
    (hodd : ℓ ≠ 2) : ¬ ℓ ∣ 2 ^ k := by
  intro hdvd
  apply hodd
  cases k with
  | zero =>
      simp only [pow_zero] at hdvd
      have : ℓ = 1 := Nat.dvd_one.mp hdvd
      exact absurd this hℓ.ne_one
  | succ k' =>
      have h2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2
      · exact absurd h1 hℓ.ne_one
      · exact h2

theorem odd_sub_of_even_odd {a N : ℕ} (hN : Even N) (ha : Odd a)
    (hle : a ≤ N) : Odd (N - a) := by
  obtain ⟨m, hm⟩ := hN
  obtain ⟨t, ht⟩ := ha
  refine ⟨m - t - 1, ?_⟩
  omega

theorem coprime_pow_two_of_odd {n k : ℕ} (h : Odd n) :
    Nat.Coprime n (2 ^ k) := by
  have h2 : Nat.Coprime n 2 := by
    have hodd : n % 2 = 1 := Nat.odd_iff.mp h
    have hnd : ¬ 2 ∣ n := by
      rintro ⟨c, hc⟩
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm
  exact h2.pow_right k

theorem prime_odd_of_ne_two {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 2) :
    p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h2 | ho
  · exact absurd h2 h
  · exact ho

theorem prime_not_dvd_three {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    p % 3 ≠ 0 := by
  intro h
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases (hp.eq_one_or_self_of_dvd 3 hd) with h1 | h1
  · norm_num at h1
  · omega

/-! ================================================================
    2. PREDICADOS DE GOLDBACH
================================================================ -/

def IsGoldbach (n : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n

def IsRestrictedGoldbach (a q n : ℕ) : Prop :=
  0 < q ∧ ∃ p r : ℕ,
    Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a % q

def IsTernaryGoldbach (n : ℕ) : Prop :=
  ∃ p r s : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧ p + r + s = n

def IsRestrictedTernaryGoldbach (a q n : ℕ) : Prop :=
  0 < q ∧ ∃ p r s : ℕ,
    Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧ p + r + s = n ∧ p % q = a % q

def IsQuaternaryGoldbach (n : ℕ) : Prop :=
  ∃ p r s t : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧ Nat.Prime t ∧
    p + r + s + t = n

def IsPrimeShift (p h : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (p + h)

def IsConsecutivePrimePair (p r : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime r ∧ p < r ∧
    ¬ ∃ s : ℕ, Nat.Prime s ∧ p < s ∧ s < r

def PrimeAnchoringExists (a q n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
    p₁ % q = a % q ∧ p₁ + p₂ + p₃ = n

theorem restrictedGoldbach_implies_goldbach {a q n : ℕ}
    (h : IsRestrictedGoldbach a q n) : IsGoldbach n := by
  rcases h with ⟨_, p, r, hp, hr, hsum, _⟩
  exact ⟨p, r, hp, hr, hsum⟩

theorem restrictedTernary_implies_ternary {a q n : ℕ}
    (h : IsRestrictedTernaryGoldbach a q n) : IsTernaryGoldbach n := by
  rcases h with ⟨_, p, r, s, hp, hr, hs, hsum, _⟩
  exact ⟨p, r, s, hp, hr, hs, hsum⟩

theorem anchoring_iff_restrictedTernary {a q n : ℕ} (hq : 0 < q) :
    PrimeAnchoringExists a q n ↔ IsRestrictedTernaryGoldbach a q n := by
  constructor
  · rintro ⟨p₁, p₂, p₃, h1, h2, h3, hres, hsum⟩
    exact ⟨hq, p₁, p₂, p₃, h1, h2, h3, hsum, hres⟩
  · rintro ⟨_, p₁, p₂, p₃, h1, h2, h3, hsum, hres⟩
    exact ⟨p₁, p₂, p₃, h1, h2, h3, hres, hsum⟩

theorem goldbach_lower_bound {n : ℕ} (h : IsGoldbach n) : 4 ≤ n := by
  rcases h with ⟨p, r, hp, hr, hsum⟩
  calc 4 = 2 + 2 := by norm_num
    _ ≤ p + r := Nat.add_le_add hp.two_le hr.two_le
    _ = n := hsum

theorem ternary_lower_bound {n : ℕ} (h : IsTernaryGoldbach n) : 6 ≤ n := by
  rcases h with ⟨p, r, s, hp, hr, hs, hsum⟩
  calc 6 = 2 + 2 + 2 := by norm_num
    _ ≤ p + r + s := Nat.add_le_add (Nat.add_le_add hp.two_le hr.two_le) hs.two_le
    _ = n := hsum

theorem quaternary_lower_bound {n : ℕ} (h : IsQuaternaryGoldbach n) : 8 ≤ n := by
  rcases h with ⟨p, r, s, t, hp, hr, hs, ht, hsum⟩
  have h1 : 2 + 2 + 2 + 2 ≤ p + r + s + t := by
    have := Nat.add_le_add hp.two_le hr.two_le
    have := Nat.add_le_add this hs.two_le
    have := Nat.add_le_add this ht.two_le
    omega
  omega

theorem restricted_lower_bound {a q n : ℕ}
    (h : IsRestrictedGoldbach a q n) : 4 ≤ n :=
  goldbach_lower_bound (restrictedGoldbach_implies_goldbach h)

theorem restrictedTernary_lower_bound {a q n : ℕ}
    (h : IsRestrictedTernaryGoldbach a q n) : 6 ≤ n :=
  ternary_lower_bound (restrictedTernary_implies_ternary h)

theorem consecutive_pair_order {p r : ℕ}
    (h : IsConsecutivePrimePair p r) : p < r := h.2.2.1

theorem consecutive_pair_primes {p r : ℕ}
    (h : IsConsecutivePrimePair p r) : Nat.Prime p ∧ Nat.Prime r := ⟨h.1, h.2.1⟩

theorem four_is_goldbach : IsGoldbach 4 :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num⟩

theorem six_is_ternary : IsTernaryGoldbach 6 :=
  ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem eight_is_quaternary : IsQuaternaryGoldbach 8 :=
  ⟨2, 2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem four_is_restricted_mod_two : IsRestrictedGoldbach 0 2 4 :=
  ⟨by norm_num, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem two_plus_one_is_shift : IsPrimeShift 2 1 := ⟨by norm_num, by norm_num⟩

/-! ================================================================
    3. CONJUNTOS FINITOS DE REPRESENTACIONES
================================================================ -/

def GoldbachRepresentations (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => Nat.Prime p ∧ Nat.Prime (n - p)

def RestrictedGoldbachRepresentations (a q n : ℕ) : Finset ℕ :=
  (GoldbachRepresentations n).filter fun p => p % q = a % q

def ShiftedGoldbachRepresentations (h n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p =>
    Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.Prime (p + h)

def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun p => Nat.Prime p

def primesInClassUpTo (a q N : ℕ) : Finset ℕ :=
  (primesUpTo N).filter fun p => p % q = a % q

def goldbachCount (n : ℕ) : ℕ := (GoldbachRepresentations n).card
def restrictedGoldbachCount (a q n : ℕ) : ℕ :=
  (RestrictedGoldbachRepresentations a q n).card
def shiftedGoldbachCount (h n : ℕ) : ℕ :=
  (ShiftedGoldbachRepresentations h n).card

/-- Riqueza aditiva ℛ(p): pares NO ordenados {q,r}, q ≤ r, q+r = p+1. -/
def additiveRichness (p : ℕ) : ℕ :=
  ((GoldbachRepresentations (p + 1)).filter fun q => 2 * q ≤ p + 1).card

/-- Multiplicidad desplazada N(p) del programa shifted-prime. -/
def shiftedPrimeMultiplicity (p : ℕ) : ℕ := additiveRichness p

theorem mem_goldbachRep {n p : ℕ} :
    p ∈ GoldbachRepresentations n ↔
      p < n + 1 ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
  simp only [GoldbachRepresentations, Finset.mem_filter, Finset.mem_range]

theorem mem_restrictedRep {a q n p : ℕ} :
    p ∈ RestrictedGoldbachRepresentations a q n ↔
      p < n + 1 ∧ Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a % q := by
  simp only [RestrictedGoldbachRepresentations, GoldbachRepresentations,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

theorem mem_shiftedRep {h n p : ℕ} :
    p ∈ ShiftedGoldbachRepresentations h n ↔
      p < n + 1 ∧ Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.Prime (p + h) := by
  simp only [ShiftedGoldbachRepresentations, Finset.mem_filter, Finset.mem_range]

theorem mem_primesUpTo {N p : ℕ} :
    p ∈ primesUpTo N ↔ p < N + 1 ∧ Nat.Prime p := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]

theorem mem_primesInClassUpTo {a q N p : ℕ} :
    p ∈ primesInClassUpTo a q N ↔
      p < N + 1 ∧ Nat.Prime p ∧ p % q = a % q := by
  simp only [primesInClassUpTo, primesUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem goldbach_iff_nonempty (n : ℕ) :
    IsGoldbach n ↔ (GoldbachRepresentations n).Nonempty := by
  constructor
  · rintro ⟨p, r, hp, hr, hsum⟩
    have hpn : p < n + 1 := by omega
    have hsub : n - p = r := by omega
    refine ⟨p, ?_⟩
    rw [mem_goldbachRep]
    exact ⟨hpn, hp, by rw [hsub]; exact hr⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hpn, hpp, hpr⟩ := mem_goldbachRep.mp hp
    refine ⟨p, n - p, hpp, hpr, ?_⟩
    omega

theorem restricted_iff_nonempty (a q n : ℕ) (hq : 0 < q) :
    IsRestrictedGoldbach a q n ↔
      (RestrictedGoldbachRepresentations a q n).Nonempty := by
  constructor
  · rintro ⟨_, p, r, hp, hr, hsum, hres⟩
    have hpn : p < n + 1 := by omega
    have hsub : n - p = r := by omega
    refine ⟨p, ?_⟩
    rw [mem_restrictedRep]
    exact ⟨hpn, hp, by rw [hsub]; exact hr, hres⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hpn, hpp, hpr, hres⟩ := mem_restrictedRep.mp hp
    refine ⟨hq, p, n - p, hpp, hpr, ?_, hres⟩
    omega

theorem positive_goldbach_count_iff (n : ℕ) :
    0 < goldbachCount n ↔ IsGoldbach n := by
  unfold goldbachCount
  rw [Finset.card_pos]
  exact (goldbach_iff_nonempty n).symm

theorem positive_restricted_count_iff (a q n : ℕ) (hq : 0 < q) :
    0 < restrictedGoldbachCount a q n ↔ IsRestrictedGoldbach a q n := by
  unfold restrictedGoldbachCount
  rw [Finset.card_pos]
  exact (restricted_iff_nonempty a q n hq).symm

theorem goldbachCount_eq_zero_iff (n : ℕ) :
    goldbachCount n = 0 ↔ ¬ IsGoldbach n := by
  constructor
  · intro h hn
    have := (positive_goldbach_count_iff n).mpr hn
    omega
  · intro h
    by_contra hc
    have hpos : 0 < goldbachCount n := Nat.pos_of_ne_zero hc
    exact h ((positive_goldbach_count_iff n).mp hpos)

theorem restrictedCount_eq_zero_iff (a q n : ℕ) (hq : 0 < q) :
    restrictedGoldbachCount a q n = 0 ↔ ¬ IsRestrictedGoldbach a q n := by
  constructor
  · intro h hn
    have := (positive_restricted_count_iff a q n hq).mpr hn
    omega
  · intro h
    by_contra hc
    have hpos : 0 < restrictedGoldbachCount a q n := Nat.pos_of_ne_zero hc
    exact h ((positive_restricted_count_iff a q n hq).mp hpos)

theorem restricted_representations_subset (a q n : ℕ) :
    RestrictedGoldbachRepresentations a q n ⊆ GoldbachRepresentations n := by
  unfold RestrictedGoldbachRepresentations
  exact Finset.filter_subset (fun p => p % q = a % q) (GoldbachRepresentations n)

theorem shifted_representations_subset (h n : ℕ) :
    ShiftedGoldbachRepresentations h n ⊆ GoldbachRepresentations n := by
  intro p hp
  obtain ⟨h1, h2, h3, _⟩ := mem_shiftedRep.mp hp
  rw [mem_goldbachRep]
  exact ⟨h1, h2, h3⟩

theorem restricted_count_le_unrestricted (a q n : ℕ) :
    restrictedGoldbachCount a q n ≤ goldbachCount n :=
  Finset.card_le_card (restricted_representations_subset a q n)

theorem shifted_count_le (h n : ℕ) :
    shiftedGoldbachCount h n ≤ goldbachCount n :=
  Finset.card_le_card (shifted_representations_subset h n)

theorem goldbach_count_le_range (n : ℕ) : goldbachCount n ≤ n + 1 := by
  unfold goldbachCount
  calc (GoldbachRepresentations n).card ≤ (Finset.range (n + 1)).card := by
        apply Finset.card_le_card
        unfold GoldbachRepresentations
        exact Finset.filter_subset (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
          (Finset.range (n + 1))
    _ = n + 1 := Finset.card_range _

theorem restricted_count_le_range (a q n : ℕ) :
    restrictedGoldbachCount a q n ≤ n + 1 :=
  Nat.le_trans (restricted_count_le_unrestricted a q n) (goldbach_count_le_range n)

theorem primesInClass_subset (a q N : ℕ) :
    primesInClassUpTo a q N ⊆ primesUpTo N := by
  unfold primesInClassUpTo
  exact Finset.filter_subset (fun p => p % q = a % q) (primesUpTo N)

theorem restricted_count_residue_invariant {a b q n : ℕ}
    (h : a % q = b % q) :
    restrictedGoldbachCount a q n = restrictedGoldbachCount b q n := by
  unfold restrictedGoldbachCount RestrictedGoldbachRepresentations
  rw [h]

/-- Involución canónica p ↦ n - p sobre las representaciones. -/
theorem goldbachRep_involution {n p : ℕ} (hp : p ∈ GoldbachRepresentations n) :
    n - p ∈ GoldbachRepresentations n := by
  obtain ⟨hlt, hpp, hnp⟩ := mem_goldbachRep.mp hp
  have hle : p ≤ n := by omega
  rw [mem_goldbachRep]
  refine ⟨by omega, hnp, ?_⟩
  have hsub : n - (n - p) = p := by omega
  rw [hsub]
  exact hpp

theorem additiveRichness_le_goldbachCount (p : ℕ) :
    additiveRichness p ≤ goldbachCount (p + 1) := by
  unfold additiveRichness goldbachCount
  exact Finset.card_le_card
    (Finset.filter_subset (fun q => 2 * q ≤ p + 1)
      (GoldbachRepresentations (p + 1)))

/-- Cada representación ordenada proviene de una no ordenada: cota 2·ℛ. -/
theorem goldbachCount_le_two_mul_richness (p : ℕ) :
    goldbachCount (p + 1) ≤ 2 * additiveRichness p := by
  classical
  set A := GoldbachRepresentations (p + 1) with hA
  set S := A.filter (fun q => 2 * q ≤ p + 1) with hSdef
  set T := A.filter (fun q => ¬ (2 * q ≤ p + 1)) with hTdef
  have hsplit : S.card + T.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have himg : T.image (fun q => p + 1 - q) ⊆ S := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hqA : q ∈ A := (Finset.mem_filter.mp hq).1
    obtain ⟨hlt, hqp, hnq⟩ := mem_goldbachRep.mp hqA
    have hle : q ≤ p + 1 := by omega
    have hgt : p + 1 < 2 * q := by
      have := (Finset.mem_filter.mp hq).2
      omega
    have hsub : p + 1 - (p + 1 - q) = q := by omega
    have hmem : p + 1 - q ∈ A := by
      rw [hA, mem_goldbachRep]
      refine ⟨by omega, hnq, ?_⟩
      rw [hsub]; exact hqp
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  have hinj : Set.InjOn (fun q => p + 1 - q) ((T : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ≤ p + 1 := by
      have := mem_goldbachRep.mp ((Finset.mem_filter.mp hx).1)
      omega
    have hy' : y ≤ p + 1 := by
      have := mem_goldbachRep.mp ((Finset.mem_filter.mp hy).1)
      omega
    simp only at hxy
    omega
  have hcard : (T.image (fun q => p + 1 - q)).card = T.card :=
    Finset.card_image_of_injOn hinj
  have hle : T.card ≤ S.card := by
    rw [← hcard]
    exact Finset.card_le_card himg
  have hS : S.card = additiveRichness p := rfl
  have htot : goldbachCount (p + 1) = A.card := rfl
  omega

/-! ================================================================
    4. OBSTRUCCIÓN LOCAL  (Teorema 3.1 — núcleo de toda la serie)
================================================================ -/

theorem localObstruction {a q N p₁ p₂ ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hℓq : ℓ ∣ q)
    (hNa : N % ℓ = a % ℓ) (hsum : p₁ + p₂ = N)
    (hp₂ : Nat.Prime p₂) (hres : p₁ % q = a % q) :
    p₂ = ℓ := by
  have hp1 : p₁ ≡ a [MOD ℓ] := Nat.ModEq.of_dvd hℓq hres
  have hN : N ≡ a [MOD ℓ] := hNa
  have hle : p₁ ≤ N := by omega
  have hNp1 : p₁ ≡ N [MOD ℓ] := (hN.trans hp1.symm).symm
  have hdvd : ℓ ∣ N - p₁ := (Nat.modEq_iff_dvd' hle).mp hNp1
  have hsub : N - p₁ = p₂ := by omega
  rw [hsub] at hdvd
  exact ((hp₂.eq_one_or_self_of_dvd ℓ hdvd).resolve_left hℓ.ne_one).symm

theorem restrictedRep_subset_singleton_under_obstruction
    {a q N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓq : ℓ ∣ q)
    (hNa : N % ℓ = a % ℓ) :
    RestrictedGoldbachRepresentations a q N ⊆ ({N - ℓ} : Finset ℕ) := by
  intro p hp
  obtain ⟨_, hpp, hpr, hres⟩ := mem_restrictedRep.mp hp
  have hle : p ≤ N := by omega
  have hsum : p + (N - p) = N := by omega
  have h2 : N - p = ℓ := localObstruction hℓ hℓq hNa hsum hpr hres
  have hp_eq : p = N - ℓ := by omega
  simp only [Finset.mem_singleton]
  exact hp_eq

theorem restrictedCount_le_one_under_obstruction
    {a q N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓq : ℓ ∣ q)
    (hNa : N % ℓ = a % ℓ) :
    restrictedGoldbachCount a q N ≤ 1 := by
  calc restrictedGoldbachCount a q N
      ≤ ({N - ℓ} : Finset ℕ).card :=
        Finset.card_le_card
          (restrictedRep_subset_singleton_under_obstruction hℓ hℓq hNa)
    _ = 1 := Finset.card_singleton _

/-- Caracterización exacta: bajo obstrucción, el conteo es 0 si N-ℓ no es primo. -/
theorem restrictedCount_eq_zero_under_obstruction
    {a q N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓq : ℓ ∣ q)
    (hNa : N % ℓ = a % ℓ) (hnp : ¬ Nat.Prime (N - ℓ)) :
    restrictedGoldbachCount a q N = 0 := by
  have hsub := restrictedRep_subset_singleton_under_obstruction hℓ hℓq hNa
  have hempty : RestrictedGoldbachRepresentations a q N = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have hpeq : p = N - ℓ := by
      have := hsub hp
      simpa using this
    obtain ⟨_, hpp, _, _⟩ := mem_restrictedRep.mp hp
    rw [hpeq] at hpp
    exact hnp hpp
  unfold restrictedGoldbachCount
  rw [hempty]
  simp

/-- Y es exactamente 1 cuando N-ℓ es primo y cae en la clase prescrita. -/
theorem restrictedCount_eq_one_under_obstruction
    {a q N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓq : ℓ ∣ q)
    (hNa : N % ℓ = a % ℓ) (hle : ℓ ≤ N)
    (hp : Nat.Prime (N - ℓ)) (hres : (N - ℓ) % q = a % q) :
    restrictedGoldbachCount a q N = 1 := by
  have hsub := restrictedRep_subset_singleton_under_obstruction hℓ hℓq hNa
  have hmem : N - ℓ ∈ RestrictedGoldbachRepresentations a q N := by
    rw [mem_restrictedRep]
    have hsub2 : N - (N - ℓ) = ℓ := by omega
    refine ⟨by omega, hp, ?_, hres⟩
    rw [hsub2]; exact hℓ
  have heq : RestrictedGoldbachRepresentations a q N = {N - ℓ} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨hmem, fun b hb => by simpa using hsub hb⟩
  unfold restrictedGoldbachCount
  rw [heq]
  simp

theorem noObstruction_pow_two {a N k : ℕ} (ha : Odd a) (hN : Even N)
    (hle : a ≤ N) : Nat.Coprime (N - a) (2 ^ k) :=
  coprime_pow_two_of_odd (odd_sub_of_even_odd hN ha hle)

theorem pow_two_no_local_obstruction (k : ℕ) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ≠ 2 → ¬ ℓ ∣ 2 ^ k :=
  fun ℓ hℓ hodd => odd_prime_not_dvd_pow_two ℓ k hℓ hodd

/-! ================================================================
    5. SUMAS PONDERADAS LOGARÍTMICAS
================================================================ -/

lemma log_pos_of_prime {p : ℕ} (hp : Nat.Prime p) :
    0 < Real.log (p : ℝ) := by
  apply Real.log_pos
  have h : 1 < p := hp.one_lt
  exact_mod_cast h

lemma log_nonneg_of_prime {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ Real.log (p : ℝ) := (log_pos_of_prime hp).le

noncomputable def restrictedGoldbachWeightedSum (a q n : ℕ) : ℝ :=
  Finset.sum (RestrictedGoldbachRepresentations a q n)
    (fun p => Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ))

noncomputable def goldbachWeightedSum (n : ℕ) : ℝ :=
  Finset.sum (GoldbachRepresentations n)
    (fun p => Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ))

theorem restrictedWeightedSum_nonneg (a q n : ℕ) :
    0 ≤ restrictedGoldbachWeightedSum a q n := by
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨_, hpp, hnp, _⟩ := mem_restrictedRep.mp hp
  exact mul_nonneg (log_nonneg_of_prime hpp) (log_nonneg_of_prime hnp)

theorem goldbachWeightedSum_nonneg (n : ℕ) :
    0 ≤ goldbachWeightedSum n := by
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨_, hpp, hnp⟩ := mem_goldbachRep.mp hp
  exact mul_nonneg (log_nonneg_of_prime hpp) (log_nonneg_of_prime hnp)

theorem restrictedWeightedSum_pos_of_nonempty {a q n : ℕ}
    (h : (RestrictedGoldbachRepresentations a q n).Nonempty) :
    0 < restrictedGoldbachWeightedSum a q n := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨_, hpp, hnp, _⟩ := mem_restrictedRep.mp hp
  have hterm : 0 < Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) :=
    mul_pos (log_pos_of_prime hpp) (log_pos_of_prime hnp)
  have hnonneg : ∀ x ∈ RestrictedGoldbachRepresentations a q n,
      0 ≤ Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ) := by
    intro x hx
    obtain ⟨_, hx1, hx2, _⟩ := mem_restrictedRep.mp hx
    exact mul_nonneg (log_nonneg_of_prime hx1) (log_nonneg_of_prime hx2)
  have hle := Finset.single_le_sum hnonneg hp
  exact lt_of_lt_of_le hterm hle

theorem restrictedWeightedSum_eq_zero_iff {a q n : ℕ} :
    restrictedGoldbachWeightedSum a q n = 0 ↔
      restrictedGoldbachCount a q n = 0 := by
  constructor
  · intro h
    by_contra hc
    have hne : (RestrictedGoldbachRepresentations a q n).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero hc
    have hpos := restrictedWeightedSum_pos_of_nonempty hne
    linarith
  · intro h
    have hempty : RestrictedGoldbachRepresentations a q n = ∅ := by
      rw [← Finset.card_eq_zero]
      exact h
    simp [restrictedGoldbachWeightedSum, hempty]

theorem restrictedWeightedSum_pos_iff {a q n : ℕ} (hq : 0 < q) :
    0 < restrictedGoldbachWeightedSum a q n ↔ IsRestrictedGoldbach a q n := by
  constructor
  · intro h
    have hne : (RestrictedGoldbachRepresentations a q n).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      simp [restrictedGoldbachWeightedSum, hc] at h
    exact (restricted_iff_nonempty a q n hq).mpr hne
  · intro h
    exact restrictedWeightedSum_pos_of_nonempty
      ((restricted_iff_nonempty a q n hq).mp h)

/-! ================================================================
    6. SUMA TERNARIA Y DESIGUALDAD DE ANCLAJE  (202605.1753 v1, Lema 3.1)
================================================================ -/

def TernaryCond (a q n p₁ p₂ : ℕ) : Prop :=
  Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime (n - p₁ - p₂) ∧
    p₁ + p₂ ≤ n ∧ p₁ % q = a % q

instance decTernaryCond (a q n p₁ p₂ : ℕ) :
    Decidable (TernaryCond a q n p₁ p₂) := by
  unfold TernaryCond
  infer_instance

noncomputable def ternaryWeightedSum (a q n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun p₁ =>
    Finset.sum (Finset.range (n + 1)) (fun p₂ =>
      if TernaryCond a q n p₁ p₂
      then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
             Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
      else 0))

lemma ternaryCond_pos {a q n p₁ p₂ : ℕ} (h : TernaryCond a q n p₁ p₂) :
    0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
        Real.log ((n - p₁ - p₂ : ℕ) : ℝ) :=
  mul_pos (mul_pos (log_pos_of_prime h.1) (log_pos_of_prime h.2.1))
    (log_pos_of_prime h.2.2.1)

lemma ternary_summand_nonneg (a q n p₁ p₂ : ℕ) :
    0 ≤ (if TernaryCond a q n p₁ p₂
      then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
             Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
      else 0) := by
  split_ifs with h
  · exact (ternaryCond_pos h).le
  · exact le_refl 0

lemma ternary_inner_nonneg (a q n p₁ : ℕ) :
    0 ≤ Finset.sum (Finset.range (n + 1)) (fun p₂ =>
      if TernaryCond a q n p₁ p₂
      then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
             Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
      else 0) :=
  Finset.sum_nonneg fun p₂ _ => ternary_summand_nonneg a q n p₁ p₂

theorem ternaryWeightedSum_nonneg (a q n : ℕ) :
    0 ≤ ternaryWeightedSum a q n :=
  Finset.sum_nonneg fun p₁ _ => ternary_inner_nonneg a q n p₁

theorem ternaryWeightedSum_pos_of_anchoring {a q n : ℕ}
    (h : PrimeAnchoringExists a q n) : 0 < ternaryWeightedSum a q n := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hres, hsum⟩ := h
  have hle : p₁ + p₂ ≤ n := by omega
  have hp₁n : p₁ < n + 1 := by omega
  have hp₂n : p₂ < n + 1 := by omega
  have hsub : n - p₁ - p₂ = p₃ := by omega
  have hcond : TernaryCond a q n p₁ p₂ := by
    refine ⟨hp₁, hp₂, ?_, hle, hres⟩
    rw [hsub]; exact hp₃
  have hmem₁ : p₁ ∈ Finset.range (n + 1) := Finset.mem_range.mpr hp₁n
  have hmem₂ : p₂ ∈ Finset.range (n + 1) := Finset.mem_range.mpr hp₂n
  have hterm : 0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
      Real.log ((n - p₁ - p₂ : ℕ) : ℝ) := ternaryCond_pos hcond
  have hinner_nonneg : ∀ x ∈ Finset.range (n + 1),
      0 ≤ (if TernaryCond a q n p₁ x
        then Real.log (p₁ : ℝ) * Real.log (x : ℝ) *
               Real.log ((n - p₁ - x : ℕ) : ℝ)
        else 0) := fun x _ => ternary_summand_nonneg a q n p₁ x
  have hinner_term := Finset.single_le_sum hinner_nonneg hmem₂
  have hval : (if TernaryCond a q n p₁ p₂
      then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
             Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
      else 0)
      = Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
          Real.log ((n - p₁ - p₂ : ℕ) : ℝ) := by
    simp only [hcond, ite_true]
  rw [hval] at hinner_term
  have houter_nonneg : ∀ x ∈ Finset.range (n + 1),
      0 ≤ Finset.sum (Finset.range (n + 1)) (fun y =>
        if TernaryCond a q n x y
        then Real.log (x : ℝ) * Real.log (y : ℝ) *
               Real.log ((n - x - y : ℕ) : ℝ)
        else 0) := fun x _ => ternary_inner_nonneg a q n x
  have houter_term := Finset.single_le_sum houter_nonneg hmem₁
  have hpos_inner : 0 < Finset.sum (Finset.range (n + 1)) (fun y =>
      if TernaryCond a q n p₁ y
      then Real.log (p₁ : ℝ) * Real.log (y : ℝ) *
             Real.log ((n - p₁ - y : ℕ) : ℝ)
      else 0) := lt_of_lt_of_le hterm hinner_term
  exact lt_of_lt_of_le hpos_inner houter_term

theorem anchoring_of_ternaryWeightedSum_pos {a q n : ℕ}
    (h : 0 < ternaryWeightedSum a q n) : PrimeAnchoringExists a q n := by
  by_contra hc
  have hzero : ternaryWeightedSum a q n = 0 := by
    apply Finset.sum_eq_zero
    intro p₁ _
    apply Finset.sum_eq_zero
    intro p₂ _
    split_ifs with hcond
    · exfalso
      have hle : p₁ + p₂ ≤ n := hcond.2.2.2.1
      exact hc ⟨p₁, p₂, n - p₁ - p₂, hcond.1, hcond.2.1, hcond.2.2.1,
        hcond.2.2.2.2, by omega⟩
    · rfl
  linarith

theorem ternaryWeightedSum_pos_iff {a q n : ℕ} :
    0 < ternaryWeightedSum a q n ↔ PrimeAnchoringExists a q n :=
  ⟨anchoring_of_ternaryWeightedSum_pos, ternaryWeightedSum_pos_of_anchoring⟩

/-- **Lema de anclaje ponderado** (1753 v1, Lema 3.1):
    W_{a,q}(n) ≥ (log 3) · R_{a,q}(n-3) para n ≥ 9.
    Se ancla el segundo sumando en p₂ = 3. -/
theorem ternary_anchoring_inequality (a q n : ℕ) (hn : 9 ≤ n) :
    Real.log 3 * restrictedGoldbachWeightedSum a q (n - 3)
      ≤ ternaryWeightedSum a q n := by
  classical
  set S := RestrictedGoldbachRepresentations a q (n - 3) with hSdef
  have hSsub : S ⊆ Finset.range (n + 1) := by
    intro p hp
    have hlt := (mem_restrictedRep.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  have h3mem : (3 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hcond : ∀ p ∈ S, TernaryCond a q n p 3 := by
    intro p hp
    obtain ⟨hlt, hpp, hnp, hres⟩ := mem_restrictedRep.mp hp
    have hle : p ≤ n - 3 := by omega
    have hsub : n - p - 3 = (n - 3) - p := by omega
    refine ⟨hpp, by norm_num, ?_, by omega, hres⟩
    rw [hsub]; exact hnp
  have hpoint : ∀ p ∈ S,
      Real.log (p : ℝ) * Real.log 3 * Real.log ((n - p - 3 : ℕ) : ℝ)
        ≤ Finset.sum (Finset.range (n + 1)) (fun p₂ =>
            if TernaryCond a q n p p₂
            then Real.log (p : ℝ) * Real.log (p₂ : ℝ) *
                   Real.log ((n - p - p₂ : ℕ) : ℝ)
            else 0) := by
    intro p hp
    have hnn : ∀ x ∈ Finset.range (n + 1),
        0 ≤ (if TernaryCond a q n p x
          then Real.log (p : ℝ) * Real.log (x : ℝ) *
                 Real.log ((n - p - x : ℕ) : ℝ) else 0) :=
      fun x _ => ternary_summand_nonneg a q n p x
    have hsingle := Finset.single_le_sum hnn h3mem
    have hval : (if TernaryCond a q n p 3
        then Real.log (p : ℝ) * Real.log (3 : ℕ) *
               Real.log ((n - p - 3 : ℕ) : ℝ) else 0)
        = Real.log (p : ℝ) * Real.log 3 * Real.log ((n - p - 3 : ℕ) : ℝ) := by
      split_ifs with h
      · norm_num
      · exact absurd (hcond p hp) h
    rw [hval] at hsingle
    exact hsingle
  have hsumeq :
      Finset.sum S (fun p =>
        Real.log (p : ℝ) * Real.log 3 * Real.log ((n - p - 3 : ℕ) : ℝ))
        = Real.log 3 * restrictedGoldbachWeightedSum a q (n - 3) := by
    rw [hSdef, restrictedGoldbachWeightedSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hlt := (mem_restrictedRep.mp hp).1
    have hsub : n - p - 3 = (n - 3) - p := by omega
    rw [hsub]
    ring
  have hstep1 :
      Finset.sum S (fun p =>
        Real.log (p : ℝ) * Real.log 3 * Real.log ((n - p - 3 : ℕ) : ℝ))
        ≤ Finset.sum S (fun p₁ => Finset.sum (Finset.range (n + 1)) (fun p₂ =>
            if TernaryCond a q n p₁ p₂
            then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
                   Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
            else 0)) :=
    Finset.sum_le_sum hpoint
  have hstep2 :
      Finset.sum S (fun p₁ => Finset.sum (Finset.range (n + 1)) (fun p₂ =>
            if TernaryCond a q n p₁ p₂
            then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) *
                   Real.log ((n - p₁ - p₂ : ℕ) : ℝ)
            else 0))
        ≤ ternaryWeightedSum a q n :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub
      (fun i _ _ => ternary_inner_nonneg a q n i)
  linarith [hsumeq, hstep1, hstep2]

/-- Corolario: positividad binaria desplazada ⟹ positividad ternaria. -/
theorem ternary_pos_of_restricted_pos {a q n : ℕ} (hn : 9 ≤ n) (hq : 0 < q)
    (h : IsRestrictedGoldbach a q (n - 3)) : 0 < ternaryWeightedSum a q n := by
  have hR : 0 < restrictedGoldbachWeightedSum a q (n - 3) :=
    (restrictedWeightedSum_pos_iff hq).mpr h
  have h3 : (0 : ℝ) < Real.log 3 := by
    apply Real.log_pos
    norm_num
  have := ternary_anchoring_inequality a q n hn
  have hpos : 0 < Real.log 3 * restrictedGoldbachWeightedSum a q (n - 3) :=
    mul_pos h3 hR
  linarith

/-! ================================================================
    7. TAXONOMÍA MIRROR / ANCHOR-3 / ORPHAN  (202603.0717 v4, §4)
================================================================ -/

def IsMirrorPrime (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime ((p + 1) / 2)

instance : DecidablePred IsMirrorPrime := fun p => by
  unfold IsMirrorPrime
  infer_instance

def IsAnchor3Prime (p : ℕ) : Prop := Nat.Prime p ∧ 5 < p ∧ Nat.Prime (p - 2)
def IsOrphanPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ IsMirrorPrime p ∧ ¬ IsAnchor3Prime p

theorem mirror_three : IsMirrorPrime 3 := ⟨by norm_num, by norm_num⟩
theorem mirror_five : IsMirrorPrime 5 := ⟨by norm_num, by norm_num⟩
theorem mirror_thirteen : IsMirrorPrime 13 := ⟨by norm_num, by norm_num⟩
theorem mirror_sixtyone : IsMirrorPrime 61 := ⟨by norm_num, by norm_num⟩
theorem mirror_seventythree : IsMirrorPrime 73 := ⟨by norm_num, by norm_num⟩

/-- **Teorema de congruencia Mirror** (v4 Thm 4.3, corregido a p > 5). -/
theorem mirror_mod_twelve {p : ℕ} (hp : IsMirrorPrime p) (hp5 : 5 < p) :
    p % 12 = 1 := by
  obtain ⟨hpp, hq⟩ := hp
  have hodd : p % 2 = 1 := prime_odd_of_ne_two hpp (by omega)
  have hq3 : 3 < (p + 1) / 2 := by omega
  have hqodd : ((p + 1) / 2) % 2 = 1 := prime_odd_of_ne_two hq (by omega)
  have hp3 : p % 3 ≠ 0 := prime_not_dvd_three hpp (by omega)
  have hq3' := prime_not_dvd_three hq hq3
  obtain ⟨m, hm⟩ : ∃ m, (p + 1) / 2 = 2 * m + 1 :=
    ⟨(p + 1) / 2 / 2, by omega⟩
  have hpm : p = 4 * m + 1 := by omega
  rw [hm] at hq3'
  have h3 : p % 3 = 1 := by
    have : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 3 <;> omega
  have : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 12 <;> omega

/-- Excepcionalidad de p = 5 (v4 Remark 4.4). -/
theorem mirror_five_exceptional : IsMirrorPrime 5 ∧ ¬ (5 % 12 = 1) :=
  ⟨mirror_five, by norm_num⟩

/-- **Brecha Mirror** (v4 Cor 4.5): 12 divide toda brecha entre Mirror > 5. -/
theorem mirror_gap_dvd_twelve {m₁ m₂ : ℕ}
    (h₁ : IsMirrorPrime m₁) (h₂ : IsMirrorPrime m₂)
    (h5 : 5 < m₁) (hlt : m₁ < m₂) : 12 ∣ (m₂ - m₁) := by
  have ha : m₁ % 12 = 1 := mirror_mod_twelve h₁ h5
  have hb : m₂ % 12 = 1 := mirror_mod_twelve h₂ (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- La brecha mínima 12 se alcanza en (61, 73). -/
theorem mirror_gap_twelve_attained :
    IsMirrorPrime 61 ∧ IsMirrorPrime 73 ∧ 73 - 61 = 12 :=
  ⟨mirror_sixtyone, mirror_seventythree, by norm_num⟩

/-- **Congruencia Anchor-3** (v4 Thm 4.6). -/
theorem anchor3_mod_six {p : ℕ} (hp : IsAnchor3Prime p) : p % 6 = 1 := by
  obtain ⟨hpp, h5, hr⟩ := hp
  have hodd : p % 2 = 1 := prime_odd_of_ne_two hpp (by omega)
  have hp3 : p % 3 ≠ 0 := prime_not_dvd_three hpp (by omega)
  have hr3 : (p - 2) % 3 ≠ 0 := prime_not_dvd_three hr (by omega)
  have h3 : p % 3 = 1 := by
    have : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 3 <;> omega
  have : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 6 <;> omega

theorem anchor3_seven : IsAnchor3Prime 7 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem mirror_and_anchor_overlap : IsMirrorPrime 13 ∧ IsAnchor3Prime 13 :=
  ⟨mirror_thirteen, ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-! ================================================================
    8. PROBLEMA k-PRIMO DESPLAZADO  (202603.0717 v4/v5, §6)
================================================================ -/

def ShiftedKPrime (k : ℕ) (p : ℕ) : Prop :=
  ∃ qs : List ℕ, qs.length = k ∧ (∀ q ∈ qs, Nat.Prime q) ∧ qs.sum = p + 1

/-- Para p > 5 primo, en toda terna desplazada exactamente un sumando es 2. -/
theorem shifted_ternary_exactly_one_two {p q₁ q₂ q₃ : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 < p)
    (h1 : Nat.Prime q₁) (h2 : Nat.Prime q₂) (h3 : Nat.Prime q₃)
    (hsum : q₁ + q₂ + q₃ = p + 1) :
    (q₁ = 2 ∧ q₂ + q₃ = p - 1) ∨ (q₂ = 2 ∧ q₁ + q₃ = p - 1) ∨
      (q₃ = 2 ∧ q₁ + q₂ = p - 1) := by
  rcases hp.eq_two_or_odd with hpe | hpo
  · omega
  · rcases h1.eq_two_or_odd with e1 | o1 <;>
      rcases h2.eq_two_or_odd with e2 | o2 <;>
      rcases h3.eq_two_or_odd with e3 | o3 <;> omega

/-- **Equivalencia k=3 ⟺ Goldbach binario** (v5 Thm 6.2): el problema
    de existencia para k=3 es exactamente Goldbach para p-1. -/
theorem shifted_ternary_iff_goldbach {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    (∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
      q₁ + q₂ + q₃ = p + 1) ↔ IsGoldbach (p - 1) := by
  constructor
  · rintro ⟨q₁, q₂, q₃, h1, h2, h3, hsum⟩
    rcases shifted_ternary_exactly_one_two hp hp5 h1 h2 h3 hsum with
      ⟨e, hs⟩ | ⟨e, hs⟩ | ⟨e, hs⟩
    · exact ⟨q₂, q₃, h2, h3, hs⟩
    · exact ⟨q₁, q₃, h1, h3, hs⟩
    · exact ⟨q₁, q₂, h1, h2, hs⟩
  · rintro ⟨q, r, hq, hr, hsum⟩
    refine ⟨2, q, r, by norm_num, hq, hr, ?_⟩
    omega

/-- k ≥ 4: existencia para todo primo grande — depende de Helfgott (objetivo). -/
def ShiftedKGeFourObjective : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ P₀ : ℕ, ∀ p : ℕ, Nat.Prime p → P₀ ≤ p → ShiftedKPrime k p

/-! ================================================================
    9. CONJUNTOS EXCEPCIONALES
================================================================ -/

def exceptionalUpTo (P : ℕ → Prop) [DecidablePred P] (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun n => ¬ P n

def ExceptionalDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((exceptionalUpTo P X).card : ℝ) < ε * ((X : ℝ) + 1)

def ExceptionalCountBound (P : ℕ → Prop) [DecidablePred P]
    (B : ℕ → ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, ((exceptionalUpTo P X).card : ℝ) ≤ B X

def EventuallyAlways (P : ℕ → Prop) : Prop :=
  ∃ X₀ : ℕ, ∀ n ≥ X₀, P n

def ExceptionalSetFinite (P : ℕ → Prop) : Prop :=
  {n : ℕ | ¬ P n}.Finite

def restrictedExceptionalSet (a q X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun N => restrictedGoldbachCount a q N = 0)

theorem mem_restrictedExceptionalSet {a q X N : ℕ} :
    N ∈ restrictedExceptionalSet a q X ↔
      N ≤ X ∧ restrictedGoldbachWeightedSum a q N = 0 := by
  simp only [restrictedExceptionalSet, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  rw [← restrictedWeightedSum_eq_zero_iff]

theorem exceptionalUpTo_subset_of_cofinite {P : ℕ → Prop} [DecidablePred P]
    {X₀ : ℕ} (h : ∀ n ≥ X₀, P n) (X : ℕ) :
    exceptionalUpTo P X ⊆ Finset.range X₀ := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  apply Finset.mem_range.mpr
  by_contra hge
  rw [not_lt] at hge
  exact hn'.2 (h n hge)

theorem exceptionalCard_le_of_cofinite {P : ℕ → Prop} [DecidablePred P]
    {X₀ : ℕ} (h : ∀ n ≥ X₀, P n) (X : ℕ) :
    (exceptionalUpTo P X).card ≤ X₀ := by
  calc (exceptionalUpTo P X).card
      ≤ (Finset.range X₀).card :=
        Finset.card_le_card (exceptionalUpTo_subset_of_cofinite h X)
    _ = X₀ := Finset.card_range _

theorem exceptionalSetFinite_iff_eventuallyAlways (P : ℕ → Prop) :
    ExceptionalSetFinite P ↔ EventuallyAlways P := by
  constructor
  · intro h
    classical
    have hf : {n : ℕ | ¬ P n}.Finite := h
    refine ⟨hf.toFinset.sup id + 1, ?_⟩
    intro n hn
    by_contra hnP
    have hmem : n ∈ hf.toFinset := (Set.Finite.mem_toFinset hf).mpr hnP
    have hle : id n ≤ hf.toFinset.sup id := Finset.le_sup hmem
    simp only [id_eq] at hle
    omega
  · rintro ⟨X₀, hX₀⟩
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range X₀))
    intro n hn
    have hn' : ¬ P n := hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    simp only [not_lt] at hge
    exact hn' (hX₀ n hge)

theorem exceptionalDensityZero_of_eventuallyAlways (P : ℕ → Prop)
    [DecidablePred P] (h : EventuallyAlways P) : ExceptionalDensityZero P := by
  obtain ⟨X₀, hX₀⟩ := h
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((X₀ : ℝ) / ε)
  refine ⟨K, ?_⟩
  intro X hX
  have hcard := exceptionalCard_le_of_cofinite hX₀ X
  have hKε : (X₀ : ℝ) < ε * (K : ℝ) := by
    have h1 : (X₀ : ℝ) / ε * ε < (K : ℝ) * ε :=
      mul_lt_mul_of_pos_right hK hε
    have h2 : (X₀ : ℝ) / ε * ε = (X₀ : ℝ) := by
      have hε' : ε ≠ 0 := ne_of_gt hε
      field_simp
    rw [h2, mul_comm] at h1
    exact h1
  have hcardR : ((exceptionalUpTo P X).card : ℝ) ≤ (X₀ : ℝ) := by
    exact_mod_cast hcard
  have hεX : ε * (K : ℝ) ≤ ε * ((X : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hε)
    have hKX : (K : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  linarith

theorem exceptionalDensityZero_of_countBound (P : ℕ → Prop)
    [DecidablePred P] (B : ℕ → ℝ) (hB : ExceptionalCountBound P B)
    (hBsmall : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, B X < ε * ((X : ℝ) + 1)) :
    ExceptionalDensityZero P := by
  obtain ⟨X₁, hX₁⟩ := hB
  intro ε hε
  obtain ⟨X₂, hX₂⟩ := hBsmall ε hε
  refine ⟨max X₁ X₂, ?_⟩
  intro X hX
  have h1 : ((exceptionalUpTo P X).card : ℝ) ≤ B X :=
    hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 : B X < ε * ((X : ℝ) + 1) :=
    hX₂ X (le_trans (le_max_right _ _) hX)
  linarith

theorem exceptionalUpTo_mono (P : ℕ → Prop) [DecidablePred P]
    {X Y : ℕ} (h : X ≤ Y) : exceptionalUpTo P X ⊆ exceptionalUpTo P Y := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  have hlt : n < Y + 1 := by
    have := Finset.mem_range.mp hn'.1
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn'.2⟩

theorem exceptionalUpTo_subset_of_implies (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ n, P n → Q n) (X : ℕ) :
    exceptionalUpTo Q X ⊆ exceptionalUpTo P X := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn'.1, fun hp => hn'.2 (h n hp)⟩

theorem exceptionalCard_mono (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ n, P n → Q n) (X : ℕ) :
    (exceptionalUpTo Q X).card ≤ (exceptionalUpTo P X).card :=
  Finset.card_le_card (exceptionalUpTo_subset_of_implies P Q h X)

/-! ================================================================
    10. PRINCIPIO DE TRANSFERENCIA  (202610.0437, Thm 4.2 / 6.2)
================================================================ -/

theorem transferPrinciple (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (M : ℕ) (hf : Function.Injective f)
    (hfg : ∀ n, f n ≤ M * n) (X : ℕ) :
    ((Finset.range (X + 1)).filter (fun n => ¬ P (f n))).card ≤
      ((Finset.range (M * X + 1)).filter (fun m => ¬ P m)).card := by
  classical
  have hsub :
      (((Finset.range (X + 1)).filter (fun n => ¬ P (f n))).image f) ⊆
        (Finset.range (M * X + 1)).filter (fun m => ¬ P m) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have ha' := Finset.mem_filter.mp ha
    have har := Finset.mem_range.mp ha'.1
    have h1 : f a ≤ M * a := hfg a
    have h2 : M * a ≤ M * X :=
      Nat.mul_le_mul_left M (Nat.lt_succ_iff.mp har)
    have h3 : f a ≤ M * X := Nat.le_trans h1 h2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h3), ha'.2⟩
  have hinj : Set.InjOn f
      (((Finset.range (X + 1)).filter (fun n => ¬ P (f n))) : Set ℕ) := hf.injOn
  have hcard := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  omega

theorem transferPrinciple_affine (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (M C : ℕ) (hf : Function.Injective f)
    (hfg : ∀ n, f n ≤ M * n + C) (X : ℕ) :
    ((Finset.range (X + 1)).filter (fun n => ¬ P (f n))).card ≤
      ((Finset.range (M * X + C + 1)).filter (fun m => ¬ P m)).card := by
  classical
  have hsub :
      (((Finset.range (X + 1)).filter (fun n => ¬ P (f n))).image f) ⊆
        (Finset.range (M * X + C + 1)).filter (fun m => ¬ P m) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have ha' := Finset.mem_filter.mp ha
    have har := Finset.mem_range.mp ha'.1
    have h1 : f a ≤ M * a + C := hfg a
    have h2 : M * a ≤ M * X :=
      Nat.mul_le_mul_left M (Nat.lt_succ_iff.mp har)
    have h3 : f a ≤ M * X + C := by omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ha'.2⟩
  have hinj : Set.InjOn f
      (((Finset.range (X + 1)).filter (fun n => ¬ P (f n))) : Set ℕ) := hf.injOn
  have hcard := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  omega

/-- Versión con multiplicidad acotada m (Thm 4.2 del paper, caso general). -/
theorem transferPrinciple_boundedMultiplicity (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (M C m : ℕ) (hfg : ∀ n, f n ≤ M * n + C) (X : ℕ)
    (hfib : ∀ b : ℕ, (((Finset.range (X + 1)).filter
      (fun n => ¬ P (f n))).filter (fun a => f a = b)).card ≤ m) :
    ((Finset.range (X + 1)).filter (fun n => ¬ P (f n))).card ≤
      m * ((Finset.range (M * X + C + 1)).filter (fun k => ¬ P k)).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ m
    (fun b _ => hfib b)
  intro a ha
  obtain ⟨har, hP⟩ := Finset.mem_filter.mp ha
  have h1 := hfg a
  have h2 : M * a ≤ M * X :=
    Nat.mul_le_mul_left M (Nat.lt_succ_iff.mp (Finset.mem_range.mp har))
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩

/-! ================================================================
    11. DAG DE GENERACIÓN DE PRIMOS  (202607.2077 v10, Prop 13.11)
================================================================ -/

/-- Operación de suma desplazada p ⊕ q = p + q - 1. -/
def shiftedSum (p q : ℕ) : ℕ := p + q - 1

theorem shiftedSum_eq_iff {p q r : ℕ} (h : 1 ≤ p + q) :
    shiftedSum p q = r ↔ p + q = r + 1 := by
  unfold shiftedSum
  omega

/-- Riqueza = número de formas de generar p mediante ⊕. -/
theorem richness_counts_generation {p q r : ℕ} (hp : 2 ≤ p) :
    shiftedSum q r = p ↔ q + r = p + 1 := by
  unfold shiftedSum
  omega

/-- Conteo de hubs dentro de una ventana finita [0, B]. -/
def hubCountIn (p B : ℕ) : ℕ :=
  ((primesUpTo B).filter
    (fun q => Nat.Prime (shiftedSum p q) ∧ shiftedSum p q ≤ B)).card

/-- (i) q = 2 nunca contribuye: p + 1 es par > 2. -/
theorem hub_two_never_contributes {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ¬ Nat.Prime (shiftedSum p 2) := by
  have hodd : p % 2 = 1 := prime_odd_of_ne_two hp (by omega)
  have heq : shiftedSum p 2 = p + 1 := by
    unfold shiftedSum
    omega
  rw [heq]
  intro hcontra
  have h2 : (p + 1) % 2 = 0 := by omega
  have hdvd : 2 ∣ (p + 1) := Nat.dvd_of_mod_eq_zero h2
  rcases hcontra.eq_one_or_self_of_dvd 2 hdvd with h1 | h1
  · norm_num at h1
  · omega

/-- (ii) Obstrucción local del lado del hub: si ℓ ∣ p+q-1 entonces r = ℓ. -/
theorem hub_local_obstruction {p q r ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r)
    (hr_eq : r = shiftedSum p q) (hpq : 1 ≤ p + q)
    (hres : (p + q) % ℓ = 1 % ℓ) : r = ℓ := by
  have hmod : (1 : ℕ) ≡ p + q [MOD ℓ] := (Nat.ModEq.symm hres)
  have hdvd : ℓ ∣ p + q - 1 := (Nat.modEq_iff_dvd' hpq).mp hmod
  have hdvdr : ℓ ∣ r := by rw [hr_eq]; exact hdvd
  exact ((hr.eq_one_or_self_of_dvd ℓ hdvdr).resolve_left hℓ.ne_one).symm

/-- (iii) Cota de ventana finita: H_B(p) ≤ π(B - p + 1). -/
theorem hubCountIn_le_primePi {p B : ℕ} (hpB : p ≤ B) :
    hubCountIn p B ≤ (primesUpTo (B - p + 1)).card := by
  apply Finset.card_le_card
  intro q hq
  have hq' := Finset.mem_filter.mp hq
  have hqp := (mem_primesUpTo.mp hq'.1).2
  have hlt := (mem_primesUpTo.mp hq'.1).1
  have hbound : p + q - 1 ≤ B := hq'.2.2
  apply mem_primesUpTo.mpr
  refine ⟨by omega, hqp⟩

/-! ================================================================
    12. ÁLGEBRA DE LA SERIE SINGULAR
================================================================ -/

namespace SingularAlgebra

/-- **Sesgo de Dirichlet** (0717 v4, eq. 3): el factor local esperado de
    S(p+1) sobre primos es 1 + 1/((ℓ-1)(ℓ-2)), no 1. -/
theorem dirichlet_bias_local_factor (ℓ : ℚ) (h1 : ℓ ≠ 1) (h2 : ℓ ≠ 2) :
    (1 / (ℓ - 1)) * ((ℓ - 1) / (ℓ - 2)) + ((ℓ - 2) / (ℓ - 1)) * 1
      = 1 + 1 / ((ℓ - 1) * (ℓ - 2)) := by
  have h1' : ℓ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : ℓ - 2 ≠ 0 := sub_ne_zero.mpr h2
  field_simp
  ring

/-- **Identidad C₂·G = C₄** (0599 v15, Prop 20.6), factor a factor. -/
theorem C2_times_G_eq_C4_local (x : ℚ) (hx : x ≠ 0) :
    (1 - 1 / x ^ 2) * (1 + 1 / x ^ 2) = 1 - 1 / x ^ 4 := by
  field_simp
  ring

/-- N_ℓ = ℓ² - 3ℓ + 3 = (ℓ-1)(ℓ-2) + 1. -/
theorem N_eq_d_plus_one (l : ℚ) :
    l ^ 2 - 3 * l + 3 = (l - 1) * (l - 2) + 1 := by ring

theorem one_sub_rminus (d : ℚ) (hd1 : d + 1 ≠ 0) :
    1 - (d * (d + 2)) / ((d + 1) ^ 2) = 1 / ((d + 1) ^ 2) := by
  field_simp
  ring

/-- Con u = 1/((ℓ-1)(ℓ-2)) se tiene u/(1+u) = 1/N_ℓ, de donde
    (1+2u)/(1+u)² = 1 - u²/(1+u)² = 1 - 1/N_ℓ². -/
theorem rminus_closed_form (u : ℚ) (hu : 1 + u ≠ 0) :
    (1 + 2 * u) / (1 + u) ^ 2 = 1 - u ^ 2 / (1 + u) ^ 2 := by
  field_simp
  ring

theorem N_ge_half_sq (l : ℝ) (hl : 5 ≤ l) :
    l ^ 2 / 2 ≤ l ^ 2 - 3 * l + 3 := by
  nlinarith [sq_nonneg (l - 5), hl]

/-- Factor local de A_m: 1 + (a_ℓ^m - 1)/(ℓ-1) con a_ℓ = (ℓ-1)/(ℓ-2). -/
theorem A_local_pos (ℓ : ℚ) (hℓ : 3 ≤ ℓ) (m : ℕ) :
    0 < 1 + (((ℓ - 1) / (ℓ - 2)) ^ m - 1) / (ℓ - 1) := by
  have h2 : (0 : ℚ) < ℓ - 2 := by linarith
  have h1 : (0 : ℚ) < ℓ - 1 := by linarith
  have ha : (1 : ℚ) ≤ (ℓ - 1) / (ℓ - 2) := by
    rw [le_div_iff₀ h2]
    linarith
  have hp : (1 : ℚ) ≤ ((ℓ - 1) / (ℓ - 2)) ^ m := one_le_pow₀ ha
  have hnum : 0 ≤ (((ℓ - 1) / (ℓ - 2)) ^ m - 1) := by linarith
  have hfrac : 0 ≤ (((ℓ - 1) / (ℓ - 2)) ^ m - 1) / (ℓ - 1) :=
    div_nonneg hnum (le_of_lt h1)
  linarith

end SingularAlgebra

/-! ================================================================
    13. CERTIFICADOS RACIONALES EXACTOS
================================================================ -/

namespace RationalCertificates

-- === Cadena de v14 REFUTADA; v15 Remark 22.10 la corrige ===
example : ¬ ((43 : ℚ) / 42 < 169 / 168) := by norm_num
example : (169 : ℚ) / 168 < 43 / 42 := by norm_num
example : (43 : ℚ) / 42 < 9 / 8 := by norm_num
example : (169 : ℚ) / 168 < 9 / 8 := by norm_num

-- === Umbral de signo (0599 v15, Cor. 22.4 / Thm 22.8) ===
example : (9 : ℚ) / 8 * (43 / 42) = 387 / 336 := by norm_num
example : (5 : ℚ) / 4 > 387 / 336 := by norm_num
example : (387 : ℚ) / 336 > 100 / 88 := by norm_num
example : (9 : ℚ) / 8 < 100 / 88 := by norm_num

-- === Lemma 22.3: cota inferior de R_∞ ===
example : (1 : ℚ)/9 + 1/169 + 1/961 + 1/8281 + 1/17689 + 1/58081 + 1/94249
    < 1183 / 10000 := by norm_num
example : (4 : ℚ) / (3 * 22 ^ 3) < 13 / 100000 := by norm_num
example : (1 : ℚ) - 11843 / 100000 > 88 / 100 := by norm_num

-- === N_ℓ = ℓ² - 3ℓ + 3 ===
example : (3 : ℤ) ^ 2 - 3 * 3 + 3 = 3 := by norm_num
example : (5 : ℤ) ^ 2 - 3 * 5 + 3 = 13 := by norm_num
example : (7 : ℤ) ^ 2 - 3 * 7 + 3 = 31 := by norm_num
example : (11 : ℤ) ^ 2 - 3 * 11 + 3 = 91 := by norm_num
example : (13 : ℤ) ^ 2 - 3 * 13 + 3 = 133 := by norm_num
example : (17 : ℤ) ^ 2 - 3 * 17 + 3 = 241 := by norm_num
example : (19 : ℤ) ^ 2 - 3 * 19 + 3 = 307 := by norm_num

-- === r⁻, r⁺ en ℓ = 3, 5 ===
example : (1 : ℚ) - 8 / 9 = 1 / 9 := by norm_num
example : (10 : ℚ) / 9 - 1 = 1 / 9 := by norm_num
example : (10 : ℚ) / 9 / (8 / 9) = 5 / 4 := by norm_num
example : (1 : ℚ) / (8 / 9) = 9 / 8 := by norm_num
example : (1 : ℚ) - 168 / 169 = 1 / 169 := by norm_num
example : (172 : ℚ) / 169 - 1 = 3 / 169 := by norm_num
example : (172 : ℚ) / 169 / (168 / 169) = 43 / 42 := by norm_num
example : (1 : ℚ) / (168 / 169) = 169 / 168 := by norm_num

-- === Orden de ratios (§21) ===
example : (186 : ℚ) / 185 < 4810 / 4743 := by norm_num
example : (4810 : ℚ) / 4743 < 1887 / 1612 := by norm_num
example : (1887 : ℚ) / 1612 < 6 / 5 := by norm_num

-- === 0035 v1 eq.(60): FALSA tal cual ===
example : ¬ ((59441 : ℚ) / 100000 * (6227 / 1000) * (4546 / 10000)
    ≤ 16812 / 10000) := by norm_num
example : (59441 : ℚ) / 100000 * (6227 / 1000) * (4546 / 10000)
    ≤ 16827 / 10000 := by norm_num
example : ¬ (2 * ((59441 : ℚ) / 100000 * (6227 / 1000) * (4546 / 10000))
    ≤ 33624 / 10000) := by norm_num
example : 2 * ((59441 : ℚ) / 100000 * (6227 / 1000) * (4546 / 10000))
    ≤ 33654 / 10000 := by norm_num

-- === 0035 v2: con s* = 5.130 la cadena SÍ cierra (18.988 ≤ 19.01) ===
example : (59441 : ℚ) / 100000 * (6227 / 1000) * (5130 / 1000)
    ≤ 1901 / 100 := by norm_num

-- === 2077 v2: el "1.6820" impreso es un error de multiplicación ===
example : (3701 : ℚ) / 1000 * (5243 / 1000) = 19404343 / 1000000 := by norm_num
example : ¬ ((3701 : ℚ) / 1000 * (5243 / 1000) ≤ 16820 / 10000) := by norm_num
example : (3701 : ℚ) / 1000 * (5243 / 1000) ≤ 1941 / 100 := by norm_num
example : 2 * ((3701 : ℚ) / 1000 * (5243 / 1000)) ≤ 3882 / 100 := by norm_num

-- === 2077 v1: cadena nominal 19.4223 ===
example : (594393 : ℚ) / 1000000 * (6233185 / 1000000) * (5242242 / 1000000)
    ≤ 1943 / 100 := by norm_num
example : (594393 : ℚ) / 1000000 * (6233185 / 1000000) * (5242242 / 1000000)
    ≥ 1942 / 100 := by norm_num

-- === κ_explicit = 4 · 1.001 = 4.004 ; κ_safe = 4.4044 > 4.40 ===
example : (4 : ℚ) * (1001 / 1000) = 4004 / 1000 := by norm_num
example : (4004 : ℚ) / 1000 * (11 / 10) = 44044 / 10000 := by norm_num
example : ¬ ((4004 : ℚ) / 1000 * (11 / 10) ≤ 44 / 10) := by norm_num
example : (4004 : ℚ) / 1000 * (11 / 10) ≤ 441 / 100 := by norm_num

-- === Constante de arco menor L⁴: 9.2 es INVÁLIDO; 9.35 es correcto ===
example : (9 : ℚ) * (103883 / 100000) = 934947 / 100000 := by norm_num
example : ¬ ((9 : ℚ) * (103883 / 100000) ≤ 92 / 10) := by norm_num
example : (9 : ℚ) * (103883 / 100000) ≤ 935 / 100 := by norm_num

-- === Hölder (1753 v1): 2.002 · 1.05 = 2.1021 > 2.10 ===
example : (2002 : ℚ) / 1000 * (105 / 100) = 21021 / 10000 := by norm_num
example : ¬ ((2002 : ℚ) / 1000 * (105 / 100) ≤ 21 / 10) := by norm_num
example : (2002 : ℚ) / 1000 * (105 / 100) ≤ 211 / 100 := by norm_num

-- === Minimizador de Stechkin: η* ≈ 0.40959, s* ≈ 5.24224 ===
-- f(η) = (1+η)³ + 1/η.  Los valores impresos 0.4395 y 0.532 NO dan 5.130.
example : ((14395 : ℚ) / 10000) ^ 3 + 10000 / 4395 > 525 / 100 := by norm_num
example : ((1532 : ℚ) / 1000) ^ 3 + 1000 / 532 > 547 / 100 := by norm_num
example : ((141 : ℚ) / 100) ^ 3 + 100 / 41 > 5242 / 1000 := by norm_num
example : ((141 : ℚ) / 100) ^ 3 + 100 / 41 < 5243 / 1000 := by norm_num
example : ¬ (((141 : ℚ) / 100) ^ 3 + 100 / 41 ≤ 5130 / 1000) := by norm_num

-- === Punto fijo GRH: log N₀(4) = 45.93 ; N₀ ≈ 10^19.9 ===
example : (2 : ℚ) * 0 + 4 = 4 := by norm_num
example : (2111 : ℚ) > 0 := by norm_num
example : (461 : ℚ) / 10 > 4593 / 100 := by norm_num

-- === Certificación Siegel: L_cert global en D = -163 ===
example : (2344 : ℚ) / 10000 < 2353 / 10000 := by norm_num
example : (235272 : ℚ) / 1000000 - 823 / 1000000 ≤ 234449 / 1000000 := by norm_num

end RationalCertificates

/-! ================================================================
    14. PESOS ABSTRACTOS Y ESQUEMA FINITO + COLA
================================================================ -/

theorem exists_pos_of_finset_sum_pos {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ)
    (_hnonneg : ∀ x ∈ s, 0 ≤ w x)
    (hpos : 0 < Finset.sum s w) : s.Nonempty := by
  by_contra hne
  have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  simp [hempty] at hpos

theorem finset_sum_nonneg {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ w x) : 0 ≤ Finset.sum s w :=
  Finset.sum_nonneg fun x hx => h x hx

def FiniteRangeVerified (P : ℕ → Prop) (N₀ : ℕ) : Prop :=
  ∀ n ≤ N₀, P n

def TailVerified (P : ℕ → Prop) (N₀ : ℕ) : Prop :=
  ∀ n > N₀, P n

theorem finite_and_tail_cover_all (P : ℕ → Prop) (N₀ : ℕ)
    (hfinite : FiniteRangeVerified P N₀)
    (htail : TailVerified P N₀) : ∀ n, P n := by
  intro n
  by_cases h : n ≤ N₀
  · exact hfinite n h
  · exact htail n (by omega)

/-! ================================================================
    15. FICHAS DE PROCEDENCIA
================================================================ -/

inductive ResultStatus where
  | provedLean
  | provedInPaperNotFormalized
  | conditional
  | computationallyVerified
  | openInSource
  | notCheckedSource
  | disputedOrVersionDependent
  | refutedArithmetic
  deriving DecidableEq, Repr

structure SourceLocation where
  family : String
  version : String
  url : String
  page : Option Nat := none
  sectionName : Option String := none
  theoremName : Option String := none
  deriving Repr

structure ResultRecord where
  identifier : String
  statementDescription : String
  status : ResultStatus
  source : SourceLocation
  assumptions : List String := []
  deriving Repr

def src_0717_v10 : SourceLocation :=
  { family := "202603.0717", version := "v10"
    url := "https://www.preprints.org/frontend/manuscript/3d25f540ac47307c5bb9f5ea06ea2ef8/download_pub"
    sectionName := some "3", theoremName := some "Theorem 3.1" }

def src_0717_v4 : SourceLocation :=
  { family := "202603.0717", version := "v4"
    url := "https://www.preprints.org/manuscript/202603.0717/v4"
    sectionName := some "4", theoremName := some "Thm 4.3 / Cor 4.5 / Thm 4.6" }

def src_0717_v5 : SourceLocation :=
  { family := "202603.0717", version := "v5"
    url := "https://www.preprints.org/frontend/manuscript/6aa71646bf717212b73bbea73c1375ae/download_pub"
    sectionName := some "6", theoremName := some "Theorem 6.2" }

def src_0599_v15 : SourceLocation :=
  { family := "202604.0599", version := "v15"
    url := "https://www.preprints.org/frontend/manuscript/f80f25d513516b32f63d0a2b480f1672/download_pub"
    sectionName := some "22", theoremName := some "Lemma 22.2 / Remark 22.10" }

def src_0035_v1 : SourceLocation :=
  { family := "202605.0035", version := "v1"
    url := "https://www.preprints.org/frontend/manuscript/6c5bf80c5cc4ac228168a3fb926f4a68/download_pub"
    sectionName := some "6", theoremName := some "Lemma 6.4, eq. (60)" }

def src_0035_v3_journal : SourceLocation :=
  { family := "IJPRA", version := "2026, 129-140"
    url := "https://doi.org/10.29328/journal.ijpra.1001152"
    sectionName := none, theoremName := some "peer-reviewed version of 202605.0035" }

def src_1753_v1 : SourceLocation :=
  { family := "202605.1753", version := "v1"
    url := "https://www.preprints.org/frontend/manuscript/20d6f1aad599588cd85d9e1da5ee0f9f/download_pub"
    sectionName := some "3", theoremName := some "Lemma 3.1 (prime anchoring)" }

def src_0437_v2 : SourceLocation :=
  { family := "202610.0437", version := "v2"
    url := "https://www.preprints.org/frontend/manuscript/c1b9b873ff7a4a542e250416d05a841a/download_pub"
    sectionName := none, theoremName := some "Transfer principle" }

def src_2077_v10 : SourceLocation :=
  { family := "202607.2077", version := "v10"
    url := "https://www.preprints.org/frontend/manuscript/1fb521e89481d116bcaa5d339ff2b431/download_pub"
    sectionName := some "13.3", theoremName := some "Proposition 13.11" }

def rec_localObstruction : ResultRecord :=
  { identifier := "GoldbachAnderson.localObstruction"
    statementDescription :=
      "ℓ primo, ℓ ∣ q, N ≡ a (mod ℓ), p₁ ≡ a (mod q), p₁+p₂=N, p₂ primo ⟹ p₂ = ℓ."
    status := ResultStatus.provedLean
    source := src_0717_v10
    assumptions := ["ℓ primo", "ℓ ∣ q", "p₂ primo"] }

def rec_obstruction_exact : ResultRecord :=
  { identifier := "restrictedCount_eq_zero/one_under_obstruction"
    statementDescription :=
      "Bajo obstrucción: conteo = 0 si N-ℓ no es primo; = 1 si lo es y cae en la clase."
    status := ResultStatus.provedLean
    source := src_0717_v10
    assumptions := ["ℓ primo", "ℓ ∣ q", "ℓ ≤ N"] }

def rec_mirror : ResultRecord :=
  { identifier := "mirror_mod_twelve / mirror_gap_dvd_twelve"
    statementDescription :=
      "Mirror p > 5 ⟹ p ≡ 1 (mod 12); 12 divide toda brecha; mínimo 12 en (61,73)."
    status := ResultStatus.provedLean
    source := src_0717_v4
    assumptions := ["p > 5", "(p+1)/2 primo"] }

def rec_anchor3 : ResultRecord :=
  { identifier := "anchor3_mod_six"
    statementDescription := "Anchor-3 p > 5 ⟹ p ≡ 1 (mod 6)."
    status := ResultStatus.provedLean
    source := src_0717_v4
    assumptions := ["p > 5", "p-2 primo"] }

def rec_k3 : ResultRecord :=
  { identifier := "shifted_ternary_iff_goldbach"
    statementDescription :=
      "Para p > 5 primo: existencia desplazada k=3 ⟺ Goldbach binario para p-1."
    status := ResultStatus.provedLean
    source := src_0717_v5
    assumptions := ["p primo", "p > 5"] }

def rec_anchoring_ineq : ResultRecord :=
  { identifier := "ternary_anchoring_inequality"
    statementDescription := "W_{a,q}(n) ≥ (log 3)·R_{a,q}(n-3) para n ≥ 9."
    status := ResultStatus.provedLean
    source := src_1753_v1
    assumptions := ["n ≥ 9"] }

def rec_transfer : ResultRecord :=
  { identifier := "transferPrinciple / transferPrinciple_affine"
    statementDescription :=
      "f inyectiva con crecimiento lineal ⟹ cota de excepcionales transferida."
    status := ResultStatus.provedLean
    source := src_0437_v2
    assumptions := ["f inyectiva", "cota de crecimiento"] }

def rec_hub : ResultRecord :=
  { identifier := "hub_two_never_contributes / hub_local_obstruction / hubCountIn_le_primePi"
    statementDescription :=
      "El conteo de hubs es un conteo de pares de primos a distancia p-1; cota de ventana."
    status := ResultStatus.provedLean
    source := src_2077_v10
    assumptions := ["p primo", "p ≤ B"] }

def rec_dirichlet_bias : ResultRecord :=
  { identifier := "SingularAlgebra.dirichlet_bias_local_factor"
    statementDescription :=
      "Factor local esperado = 1 + 1/((ℓ-1)(ℓ-2)): origen de S_∞ ≠ 1."
    status := ResultStatus.provedLean
    source := src_0717_v4
    assumptions := ["ℓ ≠ 1", "ℓ ≠ 2"] }

def rec_C2G : ResultRecord :=
  { identifier := "SingularAlgebra.C2_times_G_eq_C4_local"
    statementDescription :=
      "(1-1/x²)(1+1/x²) = 1-1/x⁴: identidad C₂·G = C₄ factor a factor."
    status := ResultStatus.provedLean
    source := src_0599_v15
    assumptions := ["x ≠ 0"] }

def rec_chainRefuted : ResultRecord :=
  { identifier := "RationalCertificates (0035 v1 eq. 60)"
    statementDescription :=
      "0.59441·6.227·0.4546 = 1.682652... > 1.6812: la cadena impresa es falsa."
    status := ResultStatus.refutedArithmetic
    source := src_0035_v1
    assumptions := [] }

def rec_kappaRefuted : ResultRecord :=
  { identifier := "RationalCertificates (κ_safe)"
    statementDescription :=
      "4.004·1.10 = 4.4044 > 4.40: el redondeo 'κ_safe = 4.40' es inseguro."
    status := ResultStatus.refutedArithmetic
    source := src_0035_v1
    assumptions := [] }

def rec_holderRefuted : ResultRecord :=
  { identifier := "RationalCertificates (Hölder 2.10)"
    statementDescription :=
      "2.002·1.05 = 2.1021 > 2.10: la constante Hölder impresa es optimista."
    status := ResultStatus.refutedArithmetic
    source := src_1753_v1
    assumptions := [] }

def rec_stechkinRefuted : ResultRecord :=
  { identifier := "RationalCertificates (η*, s*)"
    statementDescription :=
      "f(0.4395)=5.2582, f(0.532)=5.4753, f(0.41)=5.2422: s*=5.130 es falso."
    status := ResultStatus.refutedArithmetic
    source := src_0035_v1
    assumptions := [] }

def allRecords : List ResultRecord :=
  [rec_localObstruction, rec_obstruction_exact, rec_mirror, rec_anchor3,
   rec_k3, rec_anchoring_ineq, rec_transfer, rec_hub, rec_dirichlet_bias,
   rec_C2G, rec_chainRefuted, rec_kappaRefuted, rec_holderRefuted,
   rec_stechkinRefuted]

/-! ================================================================
    16. OBJETIVOS ANALÍTICOS — Prop, NO teoremas
================================================================ -/

namespace Objectives

def SecondMomentSchema (R M : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    Finset.sum (Finset.range (X + 1)) (fun N => (R N - M N) ^ 2)
      ≤ C * (X : ℝ) ^ 3 / Real.log (X : ℝ)

def MeanSquareAllPowersSchema (R M : ℕ → ℝ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    Finset.sum (Finset.range (X + 1)) (fun N => (R N - M N) ^ 2)
      ≤ C * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ A

def AlmostAllLogSavingSchema (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((exceptionalUpTo P X).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

def SubexponentialExceptionalSchema (P : ℕ → Prop) [DecidablePred P]
    (R : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((exceptionalUpTo P X).card : ℝ)
      ≤ C * (X : ℝ) * Real.exp (-Real.sqrt (Real.log (X : ℝ)) / R)

def PowerSavingExceptionalSchema (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((exceptionalUpTo P X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

def PointwisePositivitySchema (R : ℕ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, IsEven N → 0 < R N

def ConditionalReductionSchema (H : Prop) (Conclusion : Prop) : Prop :=
  H → Conclusion

/-- Umbral para módulo q fijo, excluyendo las obstrucciones locales.
    (La versión anterior, para todo a y q, era falsa: a = 0, q = 4.) -/
def GRHThresholdSchema (q N₀ : ℕ) : Prop :=
  ∀ N a : ℕ, N₀ ≤ N → IsEven N → a < q → q ≤ N →
    Nat.Coprime a q → Nat.Coprime (N - a) q → IsRestrictedGoldbach a q N

def RestrictedTernaryAlmostAllSchema (a q : ℕ) : Prop :=
  open Classical in
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (((Finset.range (X + 1)).filter
      (fun n => IsOddNat n ∧ ¬ PrimeAnchoringExists a q n)).card : ℝ)
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-- Conjetura de multiplicidad desplazada N(p) ≥ 2 para p > 11. -/
def ShiftedMultiplicityConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → 11 < p → 2 ≤ shiftedPrimeMultiplicity p

/-- S_∞ como límite de Cesàro de S(p+1) sobre primos. -/
def SingularCesaroLimit (S : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |Finset.sum (primesUpTo X) (fun p => S (p + 1))
        / ((primesUpTo X).card : ℝ) - L| < ε

/-- Ley límite de 𝔖₀(p+h) hacia el producto de Euler aleatorio Y_h. -/
def LimitLawSchema (S : ℕ → ℝ) (h : ℕ) (CDF : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |(((primesUpTo X).filter (fun p => S (p + h) ≤ y)).card : ℝ)
        / ((primesUpTo X).card : ℝ) - CDF y| < ε

/-- Cota de Mellin con pendiente −1 (predicción P1 del programa espectral). -/
def MellinSlopeSchema (ε : ℕ → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    |Finset.sum (primesUpTo 1000000)
        (fun p => ε p * Real.cos (γ k * Real.log (p : ℝ)))| ≤ C / γ k

/-- Soporte exacto de la ley cuaternaria acotada (0599 v15 §21). -/
def QuaternarySupportSchema (_h : ℕ) (intervals : List (ℝ × ℝ)) : Prop :=
  intervals.length = 8 ∧ ∀ i j : ℕ, i < j → j < intervals.length →
    (intervals[i]!).2 < (intervals[j]!).1

/-- Brecha espectral uniforme (USG) — hipótesis, no teorema. -/
def UniformSpectralGapSchema (lam2 : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀, lam2 T ≤ (Real.log (T : ℝ)) ^ (-c)

def GlobalTargetSchema (P : ℕ → Prop) (N₀ : ℕ) : Prop :=
  FiniteRangeVerified P N₀ ∧ TailVerified P N₀

end Objectives

/-! ================================================================
    17. ESPACIOS POR FAMILIA
================================================================ -/

namespace Family202604_0599
-- FORMALIZADO: certificados racionales §§21–22, identidades C₂G=C₄, r⁻.
-- TODO_SOURCE: leyes límite, soportes exactos, momentos, Mellin, colisión.
end Family202604_0599

namespace Family202603_0717
-- FORMALIZADO: localObstruction, conteo exacto 0/1, noObstruction_pow_two,
--              taxonomía Mirror/Anchor-3, equivalencia k=3.
-- TODO_SOURCE: Thm 5.6 arcos menores, Thm 6.3 segundo momento, §7, §8.
end Family202603_0717

namespace Family202607_2077
-- FORMALIZADO: DAG (⊕, riqueza, hubs, obstrucción, cota de ventana).
-- TODO_SOURCE: parte condicional bajo teorema de valor medio de Tolev.
end Family202607_2077

namespace Family202605_0035
-- FORMALIZADO: REFUTACIÓN de (60); κ_safe = 4.4044 > 4.40.
-- CERRADO: ∀ η > 0, (1+η)³ + 1/η > 5.13 está demostrado en el módulo
--          StechkinUniversal (stechkin_lower); aquí sólo se evalúa en puntos.
-- NOTA: G = 1.41320886 refutado; G ≈ 1.413209994556 (no formalizado aquí).
-- TODO_SOURCE: versión de revista IJPRA (DOI 10.29328/journal.ijpra.1001152).
end Family202605_0035

namespace Family202605_0735
-- TODO_SOURCE: jerarquía DH/GRH, θ(A)=1−2/(A+2), log N₀(4) ≤ 46.1.
-- Esquemas: Objectives.PowerSavingExceptionalSchema, GRHThresholdSchema.
end Family202605_0735

namespace Family202605_1753
-- FORMALIZADO: ternaryWeightedSum_pos_iff Y ternary_anchoring_inequality.
-- REFUTADO: constante Hölder 2.10 (valor correcto 2.1021).
end Family202605_1753

namespace Family202606_0567
-- FORMALIZADO: densidad / cota / cofinito / finito y sus implicaciones.
-- TODO_SOURCE: reducción espectral; barrera del emparejamiento perfecto (LI).
end Family202606_0567

namespace Family202610_0437
-- FORMALIZADO: transferPrinciple, transferPrinciple_affine,
--              transferPrinciple_boundedMultiplicity.
-- TODO_SOURCE: rayos, brechas, sesgo de Lemke Oliver–Soundararajan.
end Family202610_0437

/-! ================================================================
    18. AUDITORÍA DE AXIOMAS
================================================================ -/

#print axioms sameResidue_trans
#print axioms odd_prime_not_dvd_pow_two
#print axioms prime_not_dvd_three
#print axioms coprime_pow_two_of_odd
#print axioms restrictedGoldbach_implies_goldbach
#print axioms anchoring_iff_restrictedTernary
#print axioms goldbach_lower_bound
#print axioms ternary_lower_bound
#print axioms quaternary_lower_bound
#print axioms mem_restrictedRep
#print axioms goldbach_iff_nonempty
#print axioms restricted_iff_nonempty
#print axioms positive_goldbach_count_iff
#print axioms goldbachCount_eq_zero_iff
#print axioms restrictedCount_eq_zero_iff
#print axioms restricted_count_le_unrestricted
#print axioms goldbach_count_le_range
#print axioms restricted_count_residue_invariant
#print axioms goldbachRep_involution
#print axioms additiveRichness_le_goldbachCount
#print axioms goldbachCount_le_two_mul_richness
#print axioms localObstruction
#print axioms restrictedRep_subset_singleton_under_obstruction
#print axioms restrictedCount_le_one_under_obstruction
#print axioms restrictedCount_eq_zero_under_obstruction
#print axioms restrictedCount_eq_one_under_obstruction
#print axioms noObstruction_pow_two
#print axioms pow_two_no_local_obstruction
#print axioms restrictedWeightedSum_nonneg
#print axioms restrictedWeightedSum_pos_of_nonempty
#print axioms restrictedWeightedSum_eq_zero_iff
#print axioms restrictedWeightedSum_pos_iff
#print axioms ternaryWeightedSum_nonneg
#print axioms ternaryWeightedSum_pos_of_anchoring
#print axioms anchoring_of_ternaryWeightedSum_pos
#print axioms ternaryWeightedSum_pos_iff
#print axioms ternary_anchoring_inequality
#print axioms ternary_pos_of_restricted_pos
#print axioms mirror_mod_twelve
#print axioms mirror_gap_dvd_twelve
#print axioms anchor3_mod_six
#print axioms shifted_ternary_exactly_one_two
#print axioms shifted_ternary_iff_goldbach
#print axioms exceptionalUpTo_subset_of_cofinite
#print axioms exceptionalCard_le_of_cofinite
#print axioms exceptionalSetFinite_iff_eventuallyAlways
#print axioms exceptionalDensityZero_of_eventuallyAlways
#print axioms exceptionalDensityZero_of_countBound
#print axioms exceptionalCard_mono
#print axioms transferPrinciple
#print axioms transferPrinciple_affine
#print axioms transferPrinciple_boundedMultiplicity
#print axioms shiftedSum_eq_iff
#print axioms hub_two_never_contributes
#print axioms hub_local_obstruction
#print axioms hubCountIn_le_primePi
#print axioms exists_pos_of_finset_sum_pos
#print axioms finset_sum_nonneg
#print axioms finite_and_tail_cover_all
#print axioms SingularAlgebra.dirichlet_bias_local_factor
#print axioms SingularAlgebra.C2_times_G_eq_C4_local
#print axioms SingularAlgebra.one_sub_rminus
#print axioms SingularAlgebra.rminus_closed_form
#print axioms SingularAlgebra.N_eq_d_plus_one
#print axioms SingularAlgebra.N_ge_half_sq
#print axioms SingularAlgebra.A_local_pos

/-! ================================================================
    19. CHEQUEOS FINITOS (todos verificados previamente en Python)
================================================================ -/

#eval goldbachCount 4                        -- 1
#eval goldbachCount 6                        -- 1
#eval goldbachCount 8                        -- 2
#eval goldbachCount 10                       -- 3
#eval goldbachCount 12                       -- 2
#eval goldbachCount 20                       -- 4
#eval goldbachCount 50                       -- 8
#eval goldbachCount 100                      -- 12
#eval goldbachCount 200                      -- 16
#eval restrictedGoldbachCount 1 4 100        -- 6
#eval restrictedGoldbachCount 3 4 100        -- 6
#eval restrictedGoldbachCount 0 3 100        -- 1
#eval restrictedGoldbachCount 2 3 100        -- 10
#eval shiftedGoldbachCount 1 100             -- 0
#eval shiftedGoldbachCount 2 100             -- 7
#eval shiftedGoldbachCount 6 100             -- 7
#eval (primesUpTo 100).card                  -- 25
#eval additiveRichness 13                    -- 2
#eval additiveRichness 23                    -- 3
#eval additiveRichness 41                    -- 4
#eval additiveRichness 47                    -- 5
#eval shiftedPrimeMultiplicity 11            -- 1  (frontera sharp)
#eval shiftedPrimeMultiplicity 13            -- 2
#eval hubCountIn 7 500                       -- 46
#eval hubCountIn 31 500                      -- 58
#eval ((Finset.range 2001).filter
  (fun N => N % 2 = 0 ∧ N % 3 = 1)).card     -- 333
#eval ((Finset.range 2001).filter
  (fun N => N % 2 = 0 ∧ N % 3 = 1 ∧ ¬ Nat.Prime (N - 3))).card   -- 186
#eval ((primesUpTo 100).filter (fun p => IsMirrorPrime p)).card  -- 6
#eval ((primesUpTo 100).filter (fun p => IsMirrorPrime p))       -- {3,5,13,37,61,73}

/-- Frontera sharp de la conjetura N(p) ≥ 2: N(11)=1, N(13)=2. -/
example : shiftedPrimeMultiplicity 11 = 1 := by decide
example : shiftedPrimeMultiplicity 13 = 2 := by decide

/-- Verificación finita de N(p) ≥ 2 en un rango pequeño. -/
example : ∀ p ∈ primesUpTo 60, 11 < p → 2 ≤ shiftedPrimeMultiplicity p := by
  decide

end GoldbachAnderson

/-!
# Stechkin: ∀ η > 0, (1+η)³ + 1/η > 5.13   (cierra el pendiente de "s* = 5.130 es falso")

Estado: COMPILADO en lean4web (axiomas: propext, Classical.choice, Quot.sound). La identidad algebraica que usa
`nlinarith` fue verificada en Python con Fraction (200 puntos aleatorios):

  η⁴ + 3η³ + 3η² − (413/100)η + 1  =  (η² + (3/2)η − 3/4)² + (9/4)(η − 94/225)² + 4031/90000

y 4031/90000 > 0, de modo que el cuártico es > 0 para todo η real.
Como (1+η)³ + 1/η − 513/100 = (cuártico)/η, se concluye para η > 0.
Sin sorry/admit/axiom/native_decide.
-/

namespace StechkinUniversal

theorem quartic_pos (η : ℝ) :
    0 < η ^ 4 + 3 * η ^ 3 + 3 * η ^ 2 - (413 / 100) * η + 1 := by
  nlinarith [sq_nonneg (η ^ 2 + 3 / 2 * η - 3 / 4), sq_nonneg (η - 94 / 225)]

theorem stechkin_lower (η : ℝ) (hη : 0 < η) :
    (1 + η) ^ 3 + 1 / η > 513 / 100 := by
  have hq := quartic_pos η
  have hne : η ≠ 0 := ne_of_gt hη
  have h2 : (1 + η) ^ 3 + 1 / η - 513 / 100
      = (η ^ 4 + 3 * η ^ 3 + 3 * η ^ 2 - (413 / 100) * η + 1) / η := by
    field_simp
    ring
  have h3 : 0 < (η ^ 4 + 3 * η ^ 3 + 3 * η ^ 2 - (413 / 100) * η + 1) / η := div_pos hq hη
  linarith

#print axioms quartic_pos
#print axioms stechkin_lower

end StechkinUniversal


/-!
# Goldbach_Corpus_Audit — auditoría del corpus `salida_auditoria.zip`
Generado por `generar_auditoria.py` (adjunto). Lean NO puede abrir un .zip ni descargar PDFs:
el flujo es  zip → Python (extrae y pre-verifica) → este archivo → Lean (re-verifica).

## Regla de honestidad (§0)
* Sin `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`.
* Lo extraído por regex es DATO (`def`), no teorema.
* Los `theorem` son únicamente: (a) hechos decidibles sobre el manifiesto (`decide`),
  (b) aritmética racional exacta (`norm_num`).
* Lo que NO se demuestra (completitud del corpus) es un `def … : Prop` con su negación probada.
* La clave de un documento es  familia*100 + versión, p. ej. 202603.0717 v6 ↦ 202603071706.
* Estado de compilación: archivo unificado compilado en lean4web (Lean 4.37.1 Stable + Mathlib, 20/12/2026), sin errores.
-/

set_option maxRecDepth 100000

namespace CorpusAudit

structure DocEntry where
  fam    : Nat      -- 202603.0717 ↦ 2026030717
  ver    : Nat
  sha    : Nat      -- primeros 16 hex de sha256(texto), como Nat
  words  : Nat
  posted : Nat      -- AAAAMMDD (0 = no encontrado)
  ownDoi : Bool     -- el texto contiene su propio "preprintsYYYYMM.NNNN.vN"
  deriving Repr

def entries : List DocEntry := [
  { fam := 2026030717, ver := 1, sha := 7916793707697030620, words := 11867, posted := 20260310, ownDoi := true },
  { fam := 2026030717, ver := 2, sha := 1130804385124030741, words := 3224, posted := 20260316, ownDoi := true },
  { fam := 2026030717, ver := 3, sha := 5852578162342989768, words := 5335, posted := 20260325, ownDoi := true },
  { fam := 2026030717, ver := 4, sha := 14176296816615102880, words := 17120, posted := 20260403, ownDoi := true },
  { fam := 2026030717, ver := 5, sha := 10619003934461550144, words := 9183, posted := 20260421, ownDoi := true },
  { fam := 2026030717, ver := 6, sha := 1394974405328248072, words := 5726, posted := 20260513, ownDoi := false },
  { fam := 2026030717, ver := 7, sha := 13204123943220689796, words := 7282, posted := 20260616, ownDoi := true },
  { fam := 2026030717, ver := 8, sha := 6053742831616602604, words := 11537, posted := 20260824, ownDoi := true },
  { fam := 2026030717, ver := 9, sha := 25866382065619386, words := 5776, posted := 20260831, ownDoi := true },
  { fam := 2026030717, ver := 10, sha := 13226945470601777067, words := 7468, posted := 20260928, ownDoi := false },
  { fam := 2026040599, ver := 1, sha := 11163118528569540910, words := 9474, posted := 20260409, ownDoi := true },
  { fam := 2026040599, ver := 2, sha := 3650448887589806219, words := 20982, posted := 20260415, ownDoi := true },
  { fam := 2026040599, ver := 3, sha := 13414369941513990778, words := 40130, posted := 20260509, ownDoi := true },
  { fam := 2026040599, ver := 4, sha := 17337785467838156835, words := 6071, posted := 20260623, ownDoi := true },
  { fam := 2026040599, ver := 5, sha := 5037173007649690295, words := 8702, posted := 20260630, ownDoi := true },
  { fam := 2026040599, ver := 6, sha := 5975473264656653425, words := 9233, posted := 20260819, ownDoi := true },
  { fam := 2026040599, ver := 7, sha := 17750309741287628939, words := 11624, posted := 20260831, ownDoi := true },
  { fam := 2026040599, ver := 8, sha := 15340737101491254880, words := 15214, posted := 20260916, ownDoi := false },
  { fam := 2026040599, ver := 9, sha := 6902881918863536018, words := 9112, posted := 20260924, ownDoi := false },
  { fam := 2026040599, ver := 10, sha := 750303165277708275, words := 13595, posted := 20260929, ownDoi := false },
  { fam := 2026040599, ver := 11, sha := 17169867146136395359, words := 11006, posted := 20261009, ownDoi := false },
  { fam := 2026040599, ver := 12, sha := 8075473872405875188, words := 13067, posted := 20261027, ownDoi := false },
  { fam := 2026040599, ver := 14, sha := 5969826105205646865, words := 21210, posted := 20261203, ownDoi := false },
  { fam := 2026040599, ver := 15, sha := 11224718992807236669, words := 35858, posted := 20261211, ownDoi := false },
  { fam := 2026050035, ver := 1, sha := 5508740005449662660, words := 6574, posted := 20260501, ownDoi := true },
  { fam := 2026050035, ver := 2, sha := 1394974405328248072, words := 5726, posted := 20260513, ownDoi := true },
  { fam := 2026050735, ver := 1, sha := 10117152935791502837, words := 15620, posted := 20260512, ownDoi := true },
  { fam := 2026051753, ver := 1, sha := 8453581860422542978, words := 10097, posted := 20260526, ownDoi := true },
  { fam := 2026060567, ver := 1, sha := 15548252225299877663, words := 15092, posted := 20260609, ownDoi := true },
  { fam := 2026072077, ver := 1, sha := 17080518271763349995, words := 6992, posted := 20260728, ownDoi := true },
  { fam := 2026072077, ver := 2, sha := 8681747158798534810, words := 14183, posted := 20260805, ownDoi := true },
  { fam := 2026072077, ver := 3, sha := 7502250135259284354, words := 8625, posted := 20260810, ownDoi := true },
  { fam := 2026072077, ver := 4, sha := 2528475087040932897, words := 5547, posted := 20260817, ownDoi := true },
  { fam := 2026072077, ver := 5, sha := 8137241613177415892, words := 7353, posted := 20260910, ownDoi := true },
  { fam := 2026072077, ver := 6, sha := 7051323270940566369, words := 7291, posted := 20261013, ownDoi := false },
  { fam := 2026072077, ver := 7, sha := 12892069488716164671, words := 14367, posted := 20261019, ownDoi := false },
  { fam := 2026072077, ver := 8, sha := 521844070762148064, words := 18852, posted := 20261029, ownDoi := false },
  { fam := 2026072077, ver := 10, sha := 17988043914858107948, words := 22068, posted := 20261120, ownDoi := false },
  { fam := 2026100437, ver := 1, sha := 16942888623127145180, words := 11137, posted := 20261007, ownDoi := false },
  { fam := 2026100437, ver := 2, sha := 2072529825037896887, words := 17555, posted := 20261014, ownDoi := false }
  ]

def key (e : DocEntry) : Nat := e.fam * 100 + e.ver
def present : List Nat := entries.map key

/-- Versiones públicas esperadas (Tabla 5 del paper): (familia, nº de versiones). -/
def expectedMax : List (Nat × Nat) :=
  [(2026030717, 10), (2026040599, 15), (2026050035, 3), (2026050735, 1),
   (2026051753, 1), (2026060567, 1), (2026072077, 10), (2026100437, 2)]
def expected : List Nat :=
  expectedMax.flatMap (fun p => (List.range p.2).map (fun i => p.1 * 100 + i + 1))

def missing : List Nat := expected.filter (fun k => !present.contains k)

def dupKeys : List (Nat × Nat) :=
  entries.flatMap (fun a =>
    (entries.filter (fun b => a.sha == b.sha && decide (key a < key b))).map (fun b => (key a, key b)))

def datesOf (f : Nat) : List Nat := (entries.filter (fun e => e.fam == f)).map (·.posted)
def monotone (l : List Nat) : Bool := (l.zip l.tail).all (fun p => decide (p.1 ≤ p.2))
def families : List Nat := expectedMax.map (·.1)

#eval entries.length
#eval missing
#eval dupKeys
#eval (entries.map (·.sha)).eraseDups.length
#eval (entries.filter (fun e => !e.ownDoi)).map key   -- sin DOI propio en el texto extraído (≠ desajuste)

/-! ## A. Hechos decidibles sobre el manifiesto  [Lean-verificado: decide] -/
theorem n_expected : expected.length = 43 := by decide
theorem n_entries  : entries.length = 40 := by decide
theorem n_unique   : (entries.map (·.sha)).eraseDups.length = 39 := by decide
theorem missing_eq : missing = [202604059913, 202605003503, 202607207709] := by decide
theorem dup_eq     : dupKeys = [(202603071706, 202605003502)] := by decide
theorem dates_monotone : families.all (fun f => monotone (datesOf f)) = true := by decide

/-- Objetivo (NO demostrado): que el zip contenga las 43 versiones. -/
def CorpusComplete : Prop := missing = []
theorem corpus_not_complete : ¬ CorpusComplete := by
  unfold CorpusComplete; decide

/-! ## B. Aritmética impresa en el corpus, re-decidida exactamente  [Lean-verificado: norm_num]
   `matches_*` = el valor impreso coincide con el producto exacto a ±½ ulp;
   `mismatch_*` = no coincide.  `exact_*` = producto exacto. -/
-- 0035v1_chain_3701x0.4546: 3.701 × 0.4546 = 1.6824746  (impreso 1.6820; documentos: 202605.0035 v1)
theorem exact_0035v1_chain_3701x0_4546 : ((3701:ℚ)/1000) * ((2273:ℚ)/5000) = ((8412373:ℚ)/5000000) := by norm_num
theorem mismatch_0035v1_chain_3701x0_4546 : ¬ (((33639:ℚ)/20000) ≤ ((3701:ℚ)/1000) * ((2273:ℚ)/5000) ∧ ((3701:ℚ)/1000) * ((2273:ℚ)/5000) ≤ ((33641:ℚ)/20000)) := by norm_num

-- 0035v2_chain_3701x5.130: 3.701 × 5.130 = 18.98613  (impreso 1.6820; documentos: 202605.0035 v2, 202603.0717 v6)
theorem exact_0035v2_chain_3701x5_130 : ((3701:ℚ)/1000) * ((513:ℚ)/100) = ((1898613:ℚ)/100000) := by norm_num
theorem mismatch_0035v2_chain_3701x5_130 : ¬ (((33639:ℚ)/20000) ≤ ((3701:ℚ)/1000) * ((513:ℚ)/100) ∧ ((3701:ℚ)/1000) * ((513:ℚ)/100) ≤ ((33641:ℚ)/20000)) := by norm_num

-- 0599v15_3701x5.243: 3.701 × 5.243 = 19.404343  (impreso 19.404343; documentos: 202604.0599 v15)
theorem exact_0599v15_3701x5_243 : ((3701:ℚ)/1000) * ((5243:ℚ)/1000) = ((19404343:ℚ)/1000000) := by norm_num
theorem matches_0599v15_3701x5_243 : (((7761737:ℚ)/400000) ≤ ((3701:ℚ)/1000) * ((5243:ℚ)/1000) ∧ ((3701:ℚ)/1000) * ((5243:ℚ)/1000) ≤ ((38808687:ℚ)/2000000)) := by norm_num

-- 2077v1_chain_19.4223: 0.594393 × 6.233185 × 5.242242 = 19.4223049  (impreso 19.4223; documentos: 202607.2077 v1)
theorem exact_2077v1_chain_19_4223 : ((594393:ℚ)/1000000) * ((1246637:ℚ)/200000) * ((2621121:ℚ)/500000) = ((1942230494988828261:ℚ)/100000000000000000) := by norm_num
theorem matches_2077v1_chain_19_4223 : (((77689:ℚ)/4000) ≤ ((594393:ℚ)/1000000) * ((1246637:ℚ)/200000) * ((2621121:ℚ)/500000) ∧ ((594393:ℚ)/1000000) * ((1246637:ℚ)/200000) * ((2621121:ℚ)/500000) ≤ ((388447:ℚ)/20000)) := by norm_num

-- 1753v1_3.001x2.098: 3.001 × 2.098 = 6.296098  (impreso 6.297; documentos: 202605.1753 v1)
theorem exact_1753v1_3_001x2_098 : ((3001:ℚ)/1000) * ((1049:ℚ)/500) = ((3148049:ℚ)/500000) := by norm_num
theorem mismatch_1753v1_3_001x2_098 : ¬ (((12593:ℚ)/2000) ≤ ((3001:ℚ)/1000) * ((1049:ℚ)/500) ∧ ((3001:ℚ)/1000) * ((1049:ℚ)/500) ≤ ((2519:ℚ)/400)) := by norm_num

-- 1753v1_Holder_2.002x1.05: 2.002 × 1.05 = 2.1021  (impreso 2.1021; documentos: 202605.1753 v1)
theorem exact_1753v1_Holder_2_002x1_05 : ((1001:ℚ)/500) * ((21:ℚ)/20) = ((21021:ℚ)/10000) := by norm_num
theorem matches_1753v1_Holder_2_002x1_05 : (((42041:ℚ)/20000) ≤ ((1001:ℚ)/500) * ((21:ℚ)/20) ∧ ((1001:ℚ)/500) * ((21:ℚ)/20) ≤ ((42043:ℚ)/20000)) := by norm_num

-- 0717v8_minor_arc_9x1.03883: 9 × 1.03883 = 9.34947  (impreso 9.34947; documentos: 202603.0717 v8, 202603.0717 v10)
theorem exact_0717v8_minor_arc_9x1_03883 : ((9:ℚ)/1) * ((103883:ℚ)/100000) = ((934947:ℚ)/100000) := by norm_num
theorem matches_0717v8_minor_arc_9x1_03883 : (((1869893:ℚ)/200000) ≤ ((9:ℚ)/1) * ((103883:ℚ)/100000) ∧ ((9:ℚ)/1) * ((103883:ℚ)/100000) ≤ ((373979:ℚ)/40000)) := by norm_num

-- kappa_4.004x1.1: 4.004 × 1.1 = 4.4044  (impreso 4.4044; documentos: 202607.2077 v1, 202607.2077 v2)
theorem exact_kappa_4_004x1_1 : ((1001:ℚ)/250) * ((11:ℚ)/10) = ((11011:ℚ)/2500) := by norm_num
theorem matches_kappa_4_004x1_1 : (((88087:ℚ)/20000) ≤ ((1001:ℚ)/250) * ((11:ℚ)/10) ∧ ((1001:ℚ)/250) * ((11:ℚ)/10) ≤ ((88089:ℚ)/20000)) := by norm_num

/-! ## C. Desigualdades impresas -/
-- 0035 v2 / 0717 v6: 3.701·5.130 ≤ 19.01 (la desigualdad SÍ es cierta; la igualdad intermedia '=1.6820' no)
theorem chain_0035v2_le_19_01 : (((3701:ℚ)/1000) * ((513:ℚ)/100) ≤ ((1901:ℚ)/100)) := by norm_num

-- 0035 v1 / 0717 v6 / v7 imprimen κ_safe = 4.40; 4.004·1.1 = 4.4044 > 4.40
theorem kappa_4_40_false : ¬ (((1001:ℚ)/250) * ((11:ℚ)/10) ≤ ((22:ℚ)/5)) := by norm_num

-- 1753 v1: '2.002·1.05 = 2.102 < 2.10·1.001 = 2.1021' — con valores exactos ambos lados valen 2.1021: la '<' es falsa
theorem holder_strict_false : ¬ (((1001:ℚ)/500) * ((21:ℚ)/20) < ((21021:ℚ)/10000)) := by norm_num

-- arco menor: 9·1.03883 = 9.34947 > 9.2
theorem minor_arc_9_2_false : ¬ (((9:ℚ)/1) * ((103883:ℚ)/100000) ≤ ((46:ℚ)/5)) := by norm_num

/-! ## D. Dónde se imprime cada constante (DATO extraído por regex; NO es teorema)
   Cada lista contiene claves familia*100+versión. -/
def printedIn : List (String × List Nat) := [
  ("1.6812", [202603071706, 202605003501, 202605003502]),
  ("1.6820", [202603071706, 202604059915, 202605003501, 202605003502]),
  ("5.130", [202603071706, 202603071707, 202604059904, 202604059905, 202605003502, 202605073501, 202605175301]),
  ("5.243", [202603071707, 202604059915, 202607207702]),
  ("4.4044", [202607207701, 202607207702]),
  ("4.40 (kappa)", [202603071706, 202603071707, 202604059904, 202604059905, 202605003501, 202605003502, 202605175301]),
  ("2.1021", [202605175301]),
  ("9.34947", [202603071708, 202603071709, 202603071710, 202604059906, 202604059907, 202604059908, 202604059910, 202607207704, 202607207705]),
  ("43/42", [202604059914, 202604059915]),
  ("169/168", [202604059914, 202604059915])
]
#eval printedIn

/-! ## E. Auditoría de axiomas -/

#print axioms n_expected
#print axioms n_entries
#print axioms n_unique
#print axioms missing_eq
#print axioms dup_eq
#print axioms dates_monotone
#print axioms corpus_not_complete
#print axioms exact_0035v1_chain_3701x0_4546
#print axioms mismatch_0035v1_chain_3701x0_4546
#print axioms exact_0035v2_chain_3701x5_130
#print axioms mismatch_0035v2_chain_3701x5_130
#print axioms exact_0599v15_3701x5_243
#print axioms matches_0599v15_3701x5_243
#print axioms exact_2077v1_chain_19_4223
#print axioms matches_2077v1_chain_19_4223
#print axioms exact_1753v1_3_001x2_098
#print axioms mismatch_1753v1_3_001x2_098
#print axioms exact_1753v1_Holder_2_002x1_05
#print axioms matches_1753v1_Holder_2_002x1_05
#print axioms exact_0717v8_minor_arc_9x1_03883
#print axioms matches_0717v8_minor_arc_9x1_03883
#print axioms exact_kappa_4_004x1_1
#print axioms matches_kappa_4_004x1_1
#print axioms chain_0035v2_le_19_01
#print axioms kappa_4_40_false
#print axioms holder_strict_false
#print axioms minor_arc_9_2_false

end CorpusAudit


/-! ===================== MÓDULO SupportCert ===================== -/

section SupportCertSection

/-
  Goldbach_Support_Certificates_18.lean
  ======================================================================
  Certificados aritméticos finitos detrás de g.pdf
  ("exact support of a random Euler product", ocho intervalos y G3).

  REGLA DE HONESTIDAD (la misma de tu archivo 17):
    * Nada de sorry / admit / axiom / unsafe / native_decide.
    * Lo que NO está demostrado aparece como `def ... : Prop` (objetivo),
      nunca como `theorem`.

  QUÉ SE DEMUESTRA AQUÍ (todo en forma de truncaciones FINITAS, sin
  productos infinitos):

    lamb p  = 1 + 1/((p-2)((p-1)^2+1))          (el factor λ_p)
    PP a N  = producto de lamb p sobre primos a < p ≤ N

    (A)  Identidad: lamb n * (1 - (n-1)^-4) = 1 + (n-1)^-3.
    (B)  Cola telescópica: para N ≥ Y ≥ 3 y a ≥ 3,
            PP a N * (1 - Et Y) ≤ PP a Y,   Et n = 1/(2(n-2)(n-1)).
    (C)  Cotas numéricas exactas en Y = 100 (cuatro evaluaciones).
    (D)  Para todo N ≥ 100:  PP 10 N ≤ 1003/1000 < 186/185 = lamb 7
         (la cota T_11 < λ_7 de g.pdf, en forma finita y uniforme en N).
    (E)  Fallo de Kakeya en 3, 5, 7:  PP p N < lamb p  para N ≥ 100.
    (F)  Los siete huecos entre los ocho intervalos:
            Λ_k * PP 10 N < Λ_{k+1}   (N ≥ 100).
    (G)  21 testigos de Kakeya para los primos 11 ≤ p ≤ 97.

  QUÉ QUEDA COMO OBJETIVO (def ... : Prop):
    * KakeyaAbove100  (Kakeya para todo primo p ≥ 101; el Lema 5.1 de
      g.pdf integra dθ en vez de dπ, así que su prueba no sirve tal cual).
    * SupportEightIntervals (el soporte es la unión de 8 intervalos).

  NOTA: λ_11 = 910/909 (no 227/226 como dice la Tabla 1 de g.pdf).

  ESTADO: compilado dentro del archivo unificado en lean4web (Lean 4.37.1 Stable + Mathlib, 20/12/2026), sin errores.
-/

#eval Lean.versionString

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SupportCert

/-! ## Definiciones -/

/-- λ_p = 1 + 1/((p-2)((p-1)^2+1)). -/
def lamb (p : ℕ) : ℚ := 1 + 1 / (((p : ℚ) - 2) * (((p : ℚ) - 1) ^ 2 + 1))

/-- Mayorante telescópico: Et n = 1/(2(n-2)(n-1)). -/
def Et (n : ℕ) : ℚ := 1 / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 1))

/-- Factor local: lamb n si n es primo y a < n; 1 en otro caso. -/
def fv (a n : ℕ) : ℚ := if a < n ∧ Nat.Prime n then lamb n else 1

/-- PP a N = producto de λ_p sobre primos a < p ≤ N. -/
def PP (a N : ℕ) : ℚ := ∏ n ∈ Finset.range (N + 1), fv a n

/-! ## (A) Identidad algebraica -/

lemma lamb_factor (n : ℕ) (hn : 3 ≤ n) :
    lamb n * (1 - 1 / ((n : ℚ) - 1) ^ 4) = 1 + 1 / ((n : ℚ) - 1) ^ 3 := by
  have hx : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (n : ℚ) - 2 ≠ 0 := (by linarith : (0 : ℚ) < (n : ℚ) - 2).ne'
  have h2 : ((n : ℚ) - 1) ^ 2 + 1 ≠ 0 := by positivity
  have h3 : (n : ℚ) - 1 ≠ 0 := (by linarith : (0 : ℚ) < (n : ℚ) - 1).ne'
  unfold lamb
  field_simp
  ring

/-! ## Pasos elementales sobre lamb y Et -/

lemma lamb_ge_one (n : ℕ) (hn : 3 ≤ n) : 1 ≤ lamb n := by
  have hx : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℚ) - 2 := by linarith
  have h2 : 0 < ((n : ℚ) - 1) ^ 2 + 1 := by positivity
  have h3 : 0 < 1 / (((n : ℚ) - 2) * (((n : ℚ) - 1) ^ 2 + 1)) :=
    one_div_pos.mpr (mul_pos h1 h2)
  unfold lamb
  linarith

lemma Et_nonneg (n : ℕ) (hn : 3 ≤ n) : 0 ≤ Et n := by
  have hx : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℚ) - 2 := by linarith
  have h2 : 0 < (n : ℚ) - 1 := by linarith
  unfold Et
  exact le_of_lt (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) h1) h2))

lemma Et_succ (N : ℕ) : Et (N + 1) = 1 / (2 * ((N : ℚ) - 1) * (N : ℚ)) := by
  unfold Et
  have e1 : ((N + 1 : ℕ) : ℚ) - 2 = (N : ℚ) - 1 := by push_cast; ring
  have e2 : ((N + 1 : ℕ) : ℚ) - 1 = (N : ℚ) := by push_cast; ring
  rw [e1, e2]

lemma lamb_succ (N : ℕ) :
    lamb (N + 1) = 1 + 1 / (((N : ℚ) - 1) * ((N : ℚ) ^ 2 + 1)) := by
  unfold lamb
  have e1 : ((N + 1 : ℕ) : ℚ) - 2 = (N : ℚ) - 1 := by push_cast; ring
  have e2 : ((N + 1 : ℕ) : ℚ) - 1 = (N : ℚ) := by push_cast; ring
  rw [e1, e2]

lemma Et_anti (N : ℕ) (hN : 3 ≤ N) : Et (N + 1) ≤ Et N := by
  have hx : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have h1 : 0 < (N : ℚ) - 2 := by linarith
  have h2 : 0 < (N : ℚ) - 1 := by linarith
  rw [Et_succ N]
  unfold Et
  exact one_div_le_one_div_of_le
    (mul_pos (mul_pos (by norm_num) h1) h2)
    (by nlinarith)

/-- 1/((x-1)(x^2+1)) ≤ 1/(2(x-2)(x-1)) - 1/(2(x-1)x)  para x ≥ 3. -/
lemma key_ineq (x : ℚ) (hx : 3 ≤ x) :
    1 / ((x - 1) * (x ^ 2 + 1))
      ≤ 1 / (2 * (x - 2) * (x - 1)) - 1 / (2 * (x - 1) * x) := by
  have h1 : 0 < x - 2 := by linarith
  have h2 : 0 < x - 1 := by linarith
  have h3 : 0 < x := by linarith
  have h1' : x - 2 ≠ 0 := h1.ne'
  have h2' : x - 1 ≠ 0 := h2.ne'
  have h3' : x ≠ 0 := h3.ne'
  have e : 1 / (2 * (x - 2) * (x - 1)) - 1 / (2 * (x - 1) * x)
      = 1 / ((x - 2) * (x - 1) * x) := by
    field_simp
    ring
  rw [e]
  exact one_div_le_one_div_of_le (mul_pos (mul_pos h1 h2) h3)
    (by nlinarith [mul_pos h2 (by linarith : (0 : ℚ) < 2 * x + 1)])

lemma lamb_succ_le (N : ℕ) (hN : 3 ≤ N) :
    lamb (N + 1) ≤ 1 + (Et N - Et (N + 1)) := by
  have hx : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have k := key_ineq (N : ℚ) hx
  have hE0 : Et N = 1 / (2 * ((N : ℚ) - 2) * ((N : ℚ) - 1)) := rfl
  rw [lamb_succ N, Et_succ N, hE0]
  linarith

/-! ## Propiedades de fv y PP -/

lemma fv_ge_one (a : ℕ) (ha : 3 ≤ a) (n : ℕ) : 1 ≤ fv a n := by
  unfold fv
  split_ifs with h
  · exact lamb_ge_one n (by have := h.1; omega)
  · exact le_refl _

lemma fv_le (a N : ℕ) (hN : 3 ≤ N) :
    fv a (N + 1) ≤ 1 + (Et N - Et (N + 1)) := by
  have h1 := lamb_succ_le N hN
  have h2 := Et_anti N hN
  unfold fv
  split_ifs with h
  · exact h1
  · linarith

lemma PP_succ (a N : ℕ) : PP a (N + 1) = PP a N * fv a (N + 1) := by
  unfold PP
  exact Finset.prod_range_succ (fun n => fv a n) (N + 1)

lemma PP_ge_one (a : ℕ) (ha : 3 ≤ a) (N : ℕ) : 1 ≤ PP a N := by
  induction N with
  | zero =>
    have h0 : PP a 0 = fv a 0 := by
      unfold PP
      simp
    rw [h0]
    exact fv_ge_one a ha 0
  | succ k ih =>
    rw [PP_succ]
    have h := fv_ge_one a ha (k + 1)
    nlinarith

lemma PP_nonneg (a : ℕ) (ha : 3 ≤ a) (N : ℕ) : 0 ≤ PP a N := by
  have := PP_ge_one a ha N
  linarith

/-! ## (B) Cola telescópica -/

lemma step_alg (P f d S Y' : ℚ) (hP : 0 ≤ P) (hf0 : 0 ≤ f) (hf : f ≤ 1 + d)
    (hd : 0 ≤ d) (hS : 0 ≤ S) (ih : P * (1 - S) ≤ Y') (hY : 1 ≤ Y') :
    P * f * (1 - S - d) ≤ Y' := by
  by_cases hc : 0 ≤ 1 - S - d
  · have h0 : f * (1 - S - d) ≤ (1 + d) * (1 - S - d) :=
      mul_le_mul_of_nonneg_right hf hc
    have h1 : P * (f * (1 - S - d)) ≤ P * ((1 + d) * (1 - S - d)) :=
      mul_le_mul_of_nonneg_left h0 hP
    have h3 : 0 ≤ P * (d * (S + d)) :=
      mul_nonneg hP (mul_nonneg hd (add_nonneg hS hd))
    nlinarith [h1, h3, ih]
  · rw [not_le] at hc
    have h4 : 0 ≤ P * f * (-(1 - S - d)) :=
      mul_nonneg (mul_nonneg hP hf0) (by linarith)
    nlinarith [h4, hY]

lemma tail (a : ℕ) (ha : 3 ≤ a) (Y : ℕ) (hY : 3 ≤ Y) :
    ∀ N : ℕ, Y ≤ N → Et N ≤ Et Y ∧ PP a N * (1 - (Et Y - Et N)) ≤ PP a Y := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨le_refl _, ?_⟩
    have e : 1 - (Et Y - Et Y) = 1 := by ring
    rw [e, mul_one]
  | succ N hYN ih =>
    obtain ⟨ihS, ihP⟩ := ih
    have hN3 : 3 ≤ N := le_trans hY hYN
    have hanti := Et_anti N hN3
    have hd : 0 ≤ Et N - Et (N + 1) := by linarith
    have hfle := fv_le a N hN3
    have hf0 : 0 ≤ fv a (N + 1) := by
      have := fv_ge_one a ha (N + 1)
      linarith
    have hP0 := PP_nonneg a ha N
    have hY1 := PP_ge_one a ha Y
    have key := step_alg (PP a N) (fv a (N + 1)) (Et N - Et (N + 1))
      (Et Y - Et N) (PP a Y) hP0 hf0 hfle hd (by linarith) ihP hY1
    refine ⟨by linarith, ?_⟩
    have e : 1 - (Et Y - Et (N + 1))
        = 1 - (Et Y - Et N) - (Et N - Et (N + 1)) := by ring
    rw [PP_succ, e]
    exact key

lemma tail_bound (a : ℕ) (ha : 3 ≤ a) (Y : ℕ) (hY : 3 ≤ Y) (N : ℕ) (hN : Y ≤ N) :
    PP a N * (1 - Et Y) ≤ PP a Y := by
  obtain ⟨_, h⟩ := tail a ha Y hY N hN
  have hE := Et_nonneg N (le_trans hY hN)
  have hP := PP_nonneg a ha N
  nlinarith [mul_nonneg hP hE]

lemma Et_100 : Et 100 = 1 / 19404 := by
  unfold Et
  norm_num

lemma tail_100 (a : ℕ) (ha : 3 ≤ a) (N : ℕ) (hN : 100 ≤ N) :
    PP a N * (19403 / 19404) ≤ PP a 100 := by
  have h := tail_bound a ha 100 (by norm_num) N hN
  rw [Et_100] at h
  linarith

/-! ## (C) Evaluaciones exactas en Y = 100

  Dependen de que norm_num evalúe `Nat.Prime n` dentro de `if` y de que simp
  expanda `Finset.range 101` (comprobado en lean4web). -/

lemma PP10_100 : PP 10 100 ≤ 401 / 400 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]

lemma PP7_100 : PP 7 100 ≤ 401 / 400 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]

lemma PP5_100 : PP 5 100 ≤ 126 / 125 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]

lemma PP3_100 : PP 3 100 ≤ 257 / 250 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]

/-! ## Valores exactos de lamb -/

lemma lamb3_val : lamb 3 = 6 / 5 := by unfold lamb; norm_num
lemma lamb5_val : lamb 5 = 52 / 51 := by unfold lamb; norm_num
lemma lamb7_val : lamb 7 = 186 / 185 := by unfold lamb; norm_num

/-- Correcciones a la Tabla 1 de g.pdf. -/
theorem lamb_table_corrections :
    lamb 11 = 910 / 909 ∧ lamb 17 = 3856 / 3855 ∧ lamb 23 = 10186 / 10185 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold lamb; norm_num)

/-- Los ocho extremos izquierdos Λ_S = ∏_{p∈S} λ_p, S ⊂ {3,5,7}. -/
theorem Lam_products :
    lamb 7 = 186 / 185 ∧ lamb 5 = 52 / 51 ∧ lamb 5 * lamb 7 = 3224 / 3145 ∧
    lamb 3 = 6 / 5 ∧ lamb 3 * lamb 7 = 1116 / 925 ∧
    lamb 3 * lamb 5 = 104 / 85 ∧ lamb 3 * lamb 5 * lamb 7 = 19344 / 15725 := by
  rw [lamb3_val, lamb5_val, lamb7_val]
  norm_num

/-! ## (D) Cota T_11 < λ_7, uniforme en N ≥ 100 -/

theorem T11_bound (N : ℕ) (hN : 100 ≤ N) : PP 10 N ≤ 1003 / 1000 := by
  have h := tail_100 10 (by norm_num) N hN
  have h2 := PP10_100
  linarith

theorem T11_lt_lamb7 (N : ℕ) (hN : 100 ≤ N) : PP 10 N < lamb 7 := by
  have h := T11_bound N hN
  rw [lamb7_val]
  linarith

/-! ## (E) Fallo de Kakeya en 3, 5, 7 (forma finita) -/

theorem fail_7 (N : ℕ) (hN : 100 ≤ N) : PP 7 N < lamb 7 := by
  have h := tail_100 7 (by norm_num) N hN
  have h2 := PP7_100
  rw [lamb7_val]
  linarith

theorem fail_5 (N : ℕ) (hN : 100 ≤ N) : PP 5 N < lamb 5 := by
  have h := tail_100 5 (by norm_num) N hN
  have h2 := PP5_100
  rw [lamb5_val]
  linarith

theorem fail_3 (N : ℕ) (hN : 100 ≤ N) : PP 3 N < lamb 3 := by
  have h := tail_100 3 (by norm_num) N hN
  have h2 := PP3_100
  rw [lamb3_val]
  linarith

/-! ## (F) Los siete huecos entre los ocho intervalos -/

theorem eight_gaps (N : ℕ) (hN : 100 ≤ N) :
    (1 : ℚ) * PP 10 N < 186 / 185 ∧
    (186 / 185 : ℚ) * PP 10 N < 52 / 51 ∧
    (52 / 51 : ℚ) * PP 10 N < 3224 / 3145 ∧
    (3224 / 3145 : ℚ) * PP 10 N < 6 / 5 ∧
    (6 / 5 : ℚ) * PP 10 N < 1116 / 925 ∧
    (1116 / 925 : ℚ) * PP 10 N < 104 / 85 ∧
    (104 / 85 : ℚ) * PP 10 N < 19344 / 15725 := by
  have h := T11_bound N hN
  have h0 := PP_ge_one 10 (by norm_num) N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## (G) Testigos de Kakeya: lamb p ≤ PP p Y para 11 ≤ p ≤ 97 -/

/-- Kakeya en p (forma suficiente): existe N con λ_p ≤ ∏_{p<q≤N} λ_q. -/
def KakeyaAt (p : ℕ) : Prop := ∃ N : ℕ, lamb p ≤ PP p N

theorem wit_11 : lamb 11 ≤ PP 11 23 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_13 : lamb 13 ≤ PP 13 37 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_17 : lamb 17 ≤ PP 17 23 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_19 : lamb 19 ≤ PP 19 31 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_23 : lamb 23 ≤ PP 23 37 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_29 : lamb 29 ≤ PP 29 37 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_31 : lamb 31 ≤ PP 31 43 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_37 : lamb 37 ≤ PP 37 43 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_41 : lamb 41 ≤ PP 41 47 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_43 : lamb 43 ≤ PP 43 53 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_47 : lamb 47 ≤ PP 47 59 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_53 : lamb 53 ≤ PP 53 61 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_59 : lamb 59 ≤ PP 59 67 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_61 : lamb 61 ≤ PP 61 71 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_67 : lamb 67 ≤ PP 67 73 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_71 : lamb 71 ≤ PP 71 79 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_73 : lamb 73 ≤ PP 73 83 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_79 : lamb 79 ≤ PP 79 89 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_83 : lamb 83 ≤ PP 83 97 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_89 : lamb 89 ≤ PP 89 101 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]
theorem wit_97 : lamb 97 ≤ PP 97 103 := by
  simp only [PP, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [fv, lamb]

theorem kakeya_11_to_97 :
    KakeyaAt 11 ∧ KakeyaAt 13 ∧ KakeyaAt 17 ∧ KakeyaAt 19 ∧ KakeyaAt 23 ∧
    KakeyaAt 29 ∧ KakeyaAt 31 ∧ KakeyaAt 37 ∧ KakeyaAt 41 ∧ KakeyaAt 43 ∧
    KakeyaAt 47 ∧ KakeyaAt 53 ∧ KakeyaAt 59 ∧ KakeyaAt 61 ∧ KakeyaAt 67 ∧
    KakeyaAt 71 ∧ KakeyaAt 73 ∧ KakeyaAt 79 ∧ KakeyaAt 83 ∧ KakeyaAt 89 ∧
    KakeyaAt 97 :=
  ⟨⟨23, wit_11⟩, ⟨37, wit_13⟩, ⟨23, wit_17⟩, ⟨31, wit_19⟩, ⟨37, wit_23⟩,
   ⟨37, wit_29⟩, ⟨43, wit_31⟩, ⟨43, wit_37⟩, ⟨47, wit_41⟩, ⟨53, wit_43⟩,
   ⟨59, wit_47⟩, ⟨61, wit_53⟩, ⟨67, wit_59⟩, ⟨71, wit_61⟩, ⟨73, wit_67⟩,
   ⟨79, wit_71⟩, ⟨83, wit_73⟩, ⟨89, wit_79⟩, ⟨97, wit_83⟩, ⟨101, wit_89⟩,
   ⟨103, wit_97⟩⟩

/-! ## OBJETIVOS (NO demostrados): son `def ... : Prop`, no `theorem` -/

/-- Objetivo: Kakeya para todo primo p ≥ 101.  Falta una cota de π(u) /
    suma de p^-3 correcta; el Lema 5.1 de g.pdf integra dθ en vez de dπ. -/
def KakeyaAbove100 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 101 ≤ p → KakeyaAt p

/-- Conjunto de subproductos finitos ∏_{p∈S} λ_p con S ⊂ primos impares. -/
def OddPrimeSubprods : Set ℝ :=
  {x | ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) ∧
        x = ∏ p ∈ S, ((lamb p : ℚ) : ℝ)}

/-- Los ocho extremos izquierdos de g.pdf. -/
def Lam8 : Fin 8 → ℚ :=
  ![1, 186 / 185, 52 / 51, 3224 / 3145, 6 / 5, 1116 / 925, 104 / 85, 19344 / 15725]

/-- Objetivo: el soporte (clausura de los subproductos) es la unión de ocho
    intervalos [Λ_k, Λ_k * T], con T = lim PP 10 N. -/
def SupportEightIntervals : Prop :=
  ∀ T : ℝ,
    Filter.Tendsto (fun N : ℕ => ((PP 10 N : ℚ) : ℝ)) Filter.atTop (nhds T) →
    closure OddPrimeSubprods
      = ⋃ i : Fin 8, Set.Icc ((Lam8 i : ℚ) : ℝ) (((Lam8 i : ℚ) : ℝ) * T)

end SupportCert

/-! ## Chequeos ejecutables independientes (compilados, no kernel) -/

open SupportCert in
#eval decide (PP 10 100 ≤ 401 / 400)
open SupportCert in
#eval decide (PP 5 100 ≤ 126 / 125)
open SupportCert in
#eval decide (PP 3 100 ≤ 257 / 250)
open SupportCert in
#eval lamb 11

/-! ## Auditoría de axiomas -/

#print axioms SupportCert.lamb_factor
#print axioms SupportCert.lamb_succ_le
#print axioms SupportCert.tail
#print axioms SupportCert.tail_bound
#print axioms SupportCert.PP10_100
#print axioms SupportCert.PP7_100
#print axioms SupportCert.PP5_100
#print axioms SupportCert.PP3_100
#print axioms SupportCert.Lam_products
#print axioms SupportCert.lamb_table_corrections
#print axioms SupportCert.T11_bound
#print axioms SupportCert.T11_lt_lamb7
#print axioms SupportCert.fail_7
#print axioms SupportCert.fail_5
#print axioms SupportCert.fail_3
#print axioms SupportCert.eight_gaps
#print axioms SupportCert.kakeya_11_to_97

end SupportCertSection