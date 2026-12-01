import OMAReductions.R_oeis_a300984_R1_H2_R1

open Finset OMA.S_oeis_a300984

namespace A300984FiniteNine

private def passesTrialDivision (n : ℕ) : Bool :=
  2 ≤ n && (List.range' 2 124).all fun d => n < d*d || n % d != 0

private theorem prime_passes_trial {n : ℕ} (hp : n.Prime) : passesTrialDivision n = true := by
  simp only [passesTrialDivision, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hd₂ : 2 ≤ d := (List.mem_range'_1.mp hd).1
  by_cases h : d ∣ n
  · rcases (Nat.dvd_prime hp).mp h with h₁ | he
    · omega
    · subst d
      have hsq : n < n*n := by nlinarith [hp.two_le]
      simp [hsq]
  · simp [Nat.dvd_iff_mod_eq_zero.not.mp h]

private def checkDivisors (p : ℕ) : Bool := (List.range' 2 124).all fun d =>
  p+1 ≤ d || (p+1) % d != 0 ||
  (!passesTrialDivision (d - 1) && !passesTrialDivision ((p+1) / d - 1))

private theorem checkDivisors_sound {p : ℕ} (h : checkDivisors p = true)
    {d : ℕ} (hd : 2 ≤ d) (hlarge : d < 126) (hproper : d < p+1) (hdiv : d ∣ p+1) :
    ¬ (d - 1).Prime ∧ ¬ ((p+1) / d - 1).Prime := by
  have hm : d ∈ List.range' 2 124 := by
    rw [List.mem_range'_1]
    omega
  have ht := List.all_eq_true.mp h d hm
  simp [Nat.mod_eq_zero_of_dvd hdiv, Nat.not_le.mpr hproper] at ht
  exact ⟨fun hp => by simpa [prime_passes_trial hp] using ht.1,
    fun hp => by simpa [prime_passes_trial hp] using ht.2⟩

private theorem noSmaller {p : ℕ} (hp : p < 15812) (h : checkDivisors p = true) :
    ∀ q : ℕ, q.Prime → q < p → ¬ q + 1 ∣ p + 1 := by
  intro q hq hqp hdiv
  obtain ⟨d, hd⟩ := hdiv
  have hq2 := hq.two_le
  have hd2 : 2 ≤ d := by
    by_contra! h'
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  by_cases hl : q + 1 < 126
  · exact (checkDivisors_sound h (d := q+1) (by omega) hl (by omega) ⟨d, hd⟩).1 (by simpa using hq)
  · have hdl : d < 126 := by
      by_contra! hge
      have hh := Nat.mul_le_mul (show 126 ≤ q + 1 by omega) hge
      omega
    have he : (p+1) / d = q + 1 := by
      rw [hd, Nat.mul_div_cancel _ (by omega : 0 < d)]
    have hdsmall : d < p + 1 := by
      have hmul := Nat.mul_le_mul_right d (show 2 ≤ q+1 by omega)
      omega
    exact (checkDivisors_sound h hd2 hdl hdsmall ⟨q+1, by rw [hd, Nat.mul_comm]⟩).2
      (show Nat.Prime ((p+1)/d-1) by simpa [he] using hq)

private def trialDivisors : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def screened (k : ℕ) : Bool :=
  let p := 12*k+1
  1 < p && trialDivisors.all (fun d => p == d || p % d != 0)

private theorem prime_passes {k : ℕ} (h : (12*k+1).Prime) : screened k = true := by
  simp only [screened, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.one_lt, fun d hd => ?_⟩
  have hd1 : 1 < d := by
    have hm : ∀ x ∈ trialDivisors, 1 < x := by
      simp [trialDivisors]
    exact hm d hd
  by_cases he : 12*k+1 = d
  · simp [he]
  · have hn : ¬ d ∣ 12*k+1 := fun hdp => by
      rcases (Nat.dvd_prime h).mp hdp with h1 | hp'
      · omega
      · exact he hp'.symm
    simp [he, Nat.dvd_iff_mod_eq_zero.not.mp hn]

private def witnessed (k : ℕ) : Prop :=
  let p := 12 * k + 1
  p.Prime ∧ 4 * p ^ 2 ≤ 10^9 ∧ Squarefree (3 * (1+p)) ∧
    Squarefree (7 * (1 + p + p^2) - 3 * (1+p)) ∧ checkDivisors p = true

private theorem squarefree_product : ∀ L : List ℕ, L.Nodup →
    (∀ p ∈ L, p.Prime) → Squarefree L.prod := by
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro hnd hp
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    have hp' : p.Prime := hp p (by simp)
    have hl : ∀ q ∈ L, q.Prime := fun q hq => hp q (by simp [hq])
    have hc : p.Coprime L.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp' (hl q hq)).mpr (fun e => hn (e ▸ hq))
    exact (Nat.squarefree_mul hc).mpr ⟨(Nat.irreducible_iff_nat_prime p).mpr hp' |>.squarefree,
      ih hnd' hl⟩

private theorem certify (k : ℕ) (S T : List ℕ)
    (hp : (12*k+1).Prime) (hb : 4*(12*k+1)^2 ≤ 10^9)
    (hs : S.prod = 3*(1+(12*k+1)))
    (ht : T.prod = 7*(1+(12*k+1)+(12*k+1)^2) - 3*(1+(12*k+1)))
    (hSn : S.Nodup) (hTn : T.Nodup)
    (hSp : ∀ a ∈ S, a.Prime) (hTp : ∀ a ∈ T, a.Prime)
    (hc : checkDivisors (12*k+1) = true) : witnessed k :=
  ⟨hp, hb, hs ▸ squarefree_product S hSn hSp, ht ▸ squarefree_product T hTn hTp, hc⟩

private theorem splitCount (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hab : a ≤ b) :
    ((range b).filter P).card = ((range a).filter P).card + ((Ico a b).filter P).card := by
  have hu : range b = range a ∪ Ico a b := by
    ext x
    simp only [mem_range, mem_union, mem_Ico]
    omega
  rw [hu, filter_union, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy =>
    (not_le_of_gt (mem_range.mp (mem_filter.mp hx).1)) (mem_Ico.mp (mem_filter.mp hy).1).1

private theorem countScreened (a b c : ℕ) (hab : a ≤ b)
    (h : ((List.range' a (b-a)).filter screened).length = c) :
    ((Ico a b).filter (fun k => screened k)).card = c := by
  have hI : Ico a b = (List.range' a (b-a)).toFinset := by
    rw [List.toFinset_range'_1, Nat.add_sub_of_le hab]
  rw [hI, ← List.toFinset_filter, List.toFinset_card_of_nodup]
  · exact h
  · exact (List.nodup_range').filter _

private theorem mapped_witnesses {L : List {k : ℕ // witnessed k}} {K : List ℕ}
    (h : L.map Subtype.val = K) : ∀ k ∈ K, witnessed k := by
  intro k hk
  rw [← h] at hk
  obtain ⟨⟨j, hj⟩, -, hkj⟩ := List.mem_map.mp hk
  change j = k at hkj
  exact hkj ▸ hj

private theorem join_witnesses {L K : List ℕ}
    (hL : ∀ k ∈ L, witnessed k) (hK : ∀ k ∈ K, witnessed k) :
    ∀ k ∈ L ++ K, witnessed k :=
  fun k hk => (List.mem_append.mp hk).elim (hL k) (hK k)

-- BEGIN GENERATED CERTIFICATES
private theorem upper0 : ((Ico 0 100).filter (fun k => screened k)).card = 44 := by
  exact countScreened 0 100 44 (by decide) (by rfl)

private theorem upper100 : ((Ico 100 200).filter (fun k => screened k)).card = 40 := by
  exact countScreened 100 200 40 (by decide) (by rfl)

private theorem upper200 : ((Ico 200 300).filter (fun k => screened k)).card = 36 := by
  exact countScreened 200 300 36 (by decide) (by rfl)

private theorem upper300 : ((Ico 300 400).filter (fun k => screened k)).card = 31 := by
  exact countScreened 300 400 31 (by decide) (by rfl)

private theorem upper400 : ((Ico 400 500).filter (fun k => screened k)).card = 33 := by
  exact countScreened 400 500 33 (by decide) (by rfl)

private theorem upper500 : ((Ico 500 600).filter (fun k => screened k)).card = 34 := by
  exact countScreened 500 600 34 (by decide) (by rfl)

private theorem upper600 : ((Ico 600 700).filter (fun k => screened k)).card = 41 := by
  exact countScreened 600 700 41 (by decide) (by rfl)

private theorem upper700 : ((Ico 700 800).filter (fun k => screened k)).card = 30 := by
  exact countScreened 700 800 30 (by decide) (by rfl)

private theorem upper800 : ((Ico 800 900).filter (fun k => screened k)).card = 38 := by
  exact countScreened 800 900 38 (by decide) (by rfl)

private theorem upper900 : ((Ico 900 1000).filter (fun k => screened k)).card = 28 := by
  exact countScreened 900 1000 28 (by decide) (by rfl)

private theorem upper1000 : ((Ico 1000 1100).filter (fun k => screened k)).card = 40 := by
  exact countScreened 1000 1100 40 (by decide) (by rfl)

private theorem upper1100 : ((Ico 1100 1200).filter (fun k => screened k)).card = 32 := by
  exact countScreened 1100 1200 32 (by decide) (by rfl)

private theorem upper1200 : ((Ico 1200 1300).filter (fun k => screened k)).card = 35 := by
  exact countScreened 1200 1300 35 (by decide) (by rfl)

private theorem upper1300 : ((Ico 1300 1318).filter (fun k => screened k)).card = 4 := by
  exact countScreened 1300 1318 4 (by decide) (by rfl)

private theorem upper : ((range 1318).filter (fun k => screened k)).card = 466 := by
  rw [splitCount (fun k => screened k) 1300 1318 (by decide), upper1300]
  rw [splitCount (fun k => screened k) 1200 1300 (by decide), upper1200]
  rw [splitCount (fun k => screened k) 1100 1200 (by decide), upper1100]
  rw [splitCount (fun k => screened k) 1000 1100 (by decide), upper1000]
  rw [splitCount (fun k => screened k) 900 1000 (by decide), upper900]
  rw [splitCount (fun k => screened k) 800 900 (by decide), upper800]
  rw [splitCount (fun k => screened k) 700 800 (by decide), upper700]
  rw [splitCount (fun k => screened k) 600 700 (by decide), upper600]
  rw [splitCount (fun k => screened k) 500 600 (by decide), upper500]
  rw [splitCount (fun k => screened k) 400 500 (by decide), upper400]
  rw [splitCount (fun k => screened k) 300 400 (by decide), upper300]
  rw [splitCount (fun k => screened k) 200 300 (by decide), upper200]
  rw [splitCount (fun k => screened k) 100 200 (by decide), upper100]
  rw [splitCount (fun k => screened k) 0 100 (by decide), upper0]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses0 : List {k : ℕ // witnessed k} := [
  ⟨1, certify 1 [2, 3, 7] [3, 7, 59] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨3, certify 3 [2, 3, 19] [3, 5, 11, 59] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨5, certify 5 [2, 3, 31] [3, 5, 1753] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨6, certify 6 [2, 3, 37] [3, 83, 151] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨16, certify 16 [2, 3, 97] [3, 179, 487] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨19, certify 19 [2, 3, 5, 23] [3, 241, 509] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨23, certify 23 [2, 3, 139] [3, 5, 53, 677] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨26, certify 26 [2, 3, 157] [3, 29, 53, 149] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨31, certify 31 [2, 3, 11, 17] [3, 325133] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨33, certify 33 [2, 3, 199] [3, 5, 73, 1009] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨34, certify 34 [2, 3, 5, 41] [3, 390869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨45, certify 45 [2, 3, 271] [3, 5, 73, 1873] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses1 : List {k : ℕ // witnessed k} := [
  ⟨55, certify 55 [2, 3, 331] [3, 5, 29, 31, 227] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨56, certify 56 [2, 3, 337] [3, 827, 1279] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨59, certify 59 [2, 3, 5, 71] [3, 83, 14143] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨61, certify 61 [2, 3, 367] [3, 1254653] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨69, certify 69 [2, 3, 5, 83] [3, 11, 145879] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨73, certify 73 [2, 3, 439] [3, 5, 11, 103, 317] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨83, certify 83 [2, 3, 499] [3, 5, 464137] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨84, certify 84 [2, 3, 5, 101] [3, 11, 29, 7451] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨86, certify 86 [2, 3, 11, 47] [3, 31, 80363] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨89, certify 89 [2, 3, 5, 107] [3, 83, 32143] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨91, certify 91 [2, 3, 547] [3, 11, 253543] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨93, certify 93 [2, 3, 13, 43] [3, 5, 439, 1327] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses2 : List {k : ℕ // witnessed k} := [
  ⟨94, certify 94 [2, 3, 5, 113] [3, 97, 30677] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨96, certify 96 [2, 3, 577] [3, 29, 103, 1039] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨100, certify 100 [2, 3, 601] [3, 5, 673441] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨101, certify 101 [2, 3, 607] [3, 3434813] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨103, certify 103 [2, 3, 619] [3, 5, 463, 1543] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨108, certify 108 [2, 3, 11, 59] [3, 5, 785377] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨115, certify 115 [2, 3, 691] [3, 5, 890377] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨121, certify 121 [2, 3, 727] [3, 59, 101, 827] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨124, certify 124 [2, 3, 5, 149] [3, 11, 107, 4397] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨133, certify 133 [2, 3, 17, 47] [3, 5, 31, 193, 199] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨139, certify 139 [2, 3, 5, 167] [3, 11, 591079] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨145, certify 145 [2, 3, 13, 67] [3, 5, 79, 17911] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses3 : List {k : ℕ // witnessed k} := [
  ⟨146, certify 146 [2, 3, 877] [3, 11, 652063] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨149, certify 149 [2, 3, 5, 179] [3, 1249, 5981] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨150, certify 150 [2, 3, 17, 53] [3, 5, 11, 179, 769] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨156, certify 156 [2, 3, 937] [3, 8188133] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨161, certify 161 [2, 3, 967] [3, 11, 433, 1831] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨166, certify 166 [2, 3, 997] [3, 9270773] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨168, certify 168 [2, 3, 1009] [3, 5, 11, 172643] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨178, certify 178 [2, 3, 1069] [3, 5, 59, 36131] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨180, certify 180 [2, 3, 23, 47] [3, 5, 59, 36947] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨189, certify 189 [2, 3, 5, 227] [3, 101, 271, 439] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨195, certify 195 [2, 3, 1171] [3, 5, 31, 179, 461] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨198, certify 198 [2, 3, 29, 41] [3, 5, 2637361] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses4 : List {k : ℕ // witnessed k} := [
  ⟨199, certify 199 [2, 3, 5, 239] [3, 79, 103, 1637] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨203, certify 203 [2, 3, 23, 53] [3, 5, 607, 4567] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨206, certify 206 [2, 3, 1237] [3, 14273333] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨216, certify 216 [2, 3, 1297] [3, 11, 1426543] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨223, certify 223 [2, 3, 13, 103] [3, 5, 11, 304091] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨224, certify 224 [2, 3, 5, 269] [3, 79, 213611] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨226, certify 226 [2, 3, 23, 59] [3, 31, 554123] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨233, certify 233 [2, 3, 1399] [3, 5, 1091, 3347] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨236, certify 236 [2, 3, 13, 109] [3, 3361, 5573] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨243, certify 243 [2, 3, 1459] [3, 5, 1423, 2791] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨255, certify 255 [2, 3, 1531] [3, 5, 83, 52691] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨259, certify 259 [2, 3, 5, 311] [3, 22557869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses5 : List {k : ℕ // witnessed k} := [
  ⟨264, certify 264 [2, 3, 5, 317] [3, 73, 321053] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨268, certify 268 [2, 3, 1609] [3, 5, 269, 17957] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨271, certify 271 [2, 3, 1627] [3, 11, 2245063] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨275, certify 275 [2, 3, 13, 127] [3, 5, 223, 22807] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨276, certify 276 [2, 3, 1657] [3, 25615013] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨286, certify 286 [2, 3, 17, 101] [3, 27504053] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨289, certify 289 [2, 3, 5, 347] [3, 11, 269, 9491] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨294, certify 294 [2, 3, 5, 353] [3, 29063669] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨303, certify 303 [2, 3, 17, 107] [3, 5, 31, 79, 2521] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨306, certify 306 [2, 3, 11, 167] [3, 31483733] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨311, certify 311 [2, 3, 1867] [3, 11, 919, 3217] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨314, certify 314 [2, 3, 5, 13, 29] [3, 33150869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses6 : List {k : ℕ // witnessed k} := [
  ⟨321, certify 321 [2, 3, 41, 47] [3, 34644893] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨324, certify 324 [2, 3, 5, 389] [3, 149, 236881] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨341, certify 341 [2, 3, 23, 89] [3, 53, 737641] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨348, certify 348 [2, 3, 2089] [3, 5, 11, 577, 1283] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨350, certify 350 [2, 3, 11, 191] [3, 5, 31, 265711] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨356, certify 356 [2, 3, 2137] [3, 197, 216289] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨370, certify 370 [2, 3, 2221] [3, 5, 11, 97, 8627] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨380, certify 380 [2, 3, 2281] [3, 5, 9709153] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨399, certify 399 [2, 3, 5, 479] [3, 11, 4865479] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨401, certify 401 [2, 3, 29, 83] [3, 54058013] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨409, certify 409 [2, 3, 5, 491] [3, 56235869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨411, certify 411 [2, 3, 2467] [3, 2003, 28351] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses7 : List {k : ℕ // witnessed k} := [
  ⟨416, certify 416 [2, 3, 11, 227] [3, 59, 986047] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨423, certify 423 [2, 3, 2539] [3, 5, 12030121] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨425, certify 425 [2, 3, 2551] [3, 5, 11, 127, 8693] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨426, certify 426 [2, 3, 2557] [3, 61006613] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨433, certify 433 [2, 3, 23, 113] [3, 5, 1973, 6389] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨434, certify 434 [2, 3, 5, 521] [3, 491, 128959] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨436, certify 436 [2, 3, 2617] [3, 11, 79, 151, 487] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨451, certify 451 [2, 3, 2707] [3, 6367, 10739] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨453, certify 453 [2, 3, 2719] [3, 5, 13796569] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨464, certify 464 [2, 3, 5, 557] [3, 3121, 23189] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨465, certify 465 [2, 3, 2791] [3, 5, 11, 173, 7639] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨471, certify 471 [2, 3, 11, 257] [3, 73, 1021541] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses8 : List {k : ℕ // witnessed k} := [
  ⟨474, certify 474 [2, 3, 5, 569] [3, 31, 83, 149, 197] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨475, certify 475 [2, 3, 2851] [3, 5, 59, 257099] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨489, certify 489 [2, 3, 5, 587] [3, 31, 2592899] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨490, certify 490 [2, 3, 17, 173] [3, 5, 29, 556613] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨503, certify 503 [2, 3, 3019] [3, 5, 53, 487, 659] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨506, certify 506 [2, 3, 3037] [3, 86064533] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨511, certify 511 [2, 3, 3067] [3, 173, 507361] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨518, certify 518 [2, 3, 3109] [3, 5, 701, 25733] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨523, certify 523 [2, 3, 43, 73] [3, 5, 18388681] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨525, certify 525 [2, 3, 23, 137] [3, 5, 101, 183461] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨528, certify 528 [2, 3, 3169] [3, 5, 509, 36821] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨530, certify 530 [2, 3, 3181] [3, 5, 3557, 5309] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses9 : List {k : ℕ // witnessed k} := [
  ⟨531, certify 531 [2, 3, 3187] [3, 11, 29, 199, 1493] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨539, certify 539 [2, 3, 5, 647] [3, 97653869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨544, certify 544 [2, 3, 5, 653] [3, 73, 1362653] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨546, certify 546 [2, 3, 29, 113] [3, 11, 293, 31091] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨548, certify 548 [2, 3, 11, 13, 23] [3, 5, 29, 696149] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨553, certify 553 [2, 3, 3319] [3, 5, 11, 53, 179, 197] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨555, certify 555 [2, 3, 3331] [3, 5, 20707273] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨556, certify 556 [2, 3, 47, 71] [3, 53, 73, 107, 251] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨565, certify 565 [2, 3, 3391] [3, 5, 21460057] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨569, certify 569 [2, 3, 5, 683] [3, 223, 488003] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨570, certify 570 [2, 3, 11, 311] [3, 5, 21841489] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨583, certify 583 [2, 3, 3499] [3, 5, 337, 67801] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses10 : List {k : ℕ // witnessed k} := [
  ⟨601, certify 601 [2, 3, 3607] [3, 11, 11036983] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨608, certify 608 [2, 3, 41, 89] [3, 5, 11, 937, 2411] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨609, certify 609 [2, 3, 5, 17, 43] [3, 53, 2352073] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨616, certify 616 [2, 3, 3697] [3, 127541573] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨618, certify 618 [2, 3, 3709] [3, 5, 29, 127, 6971] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨623, certify 623 [2, 3, 3739] [3, 5, 11, 149, 15919] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨628, certify 628 [2, 3, 3769] [3, 5, 131, 439, 461] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨639, certify 639 [2, 3, 5, 13, 59] [3, 631, 217499] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨640, certify 640 [2, 3, 23, 167] [3, 5, 83, 331739] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨643, certify 643 [2, 3, 17, 227] [3, 5, 27793033] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨646, certify 646 [2, 3, 3877] [3, 140264693] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨661, certify 661 [2, 3, 3967] [3, 97, 1513949] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses11 : List {k : ℕ // witnessed k} := [
  ⟨671, certify 671 [2, 3, 4027] [3, 197, 768169] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨674, certify 674 [2, 3, 5, 809] [3, 11, 317, 43787] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨675, certify 675 [2, 3, 4051] [3, 5, 31, 987991] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨684, certify 684 [2, 3, 5, 821] [3, 173, 908953] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨686, certify 686 [2, 3, 23, 179] [3, 2551, 62003] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨689, certify 689 [2, 3, 5, 827] [3, 11, 1787, 8117] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨691, certify 691 [2, 3, 11, 13, 29] [3, 31, 103, 50261] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨693, certify 693 [2, 3, 4159] [3, 5, 29, 1113197] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨696, certify 696 [2, 3, 4177] [3, 11, 14801263] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨698, certify 698 [2, 3, 59, 71] [3, 5, 79, 414559] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨699, certify 699 [2, 3, 5, 839] [3, 164220269] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨705, certify 705 [2, 3, 4231] [3, 5, 29, 1152077] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses12 : List {k : ℕ // witnessed k} := [
  ⟨719, certify 719 [2, 3, 5, 863] [3, 4177, 41597] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨720, certify 720 [2, 3, 29, 149] [3, 5, 5051, 6899] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨723, certify 723 [2, 3, 4339] [3, 5, 83, 423347] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨726, certify 726 [2, 3, 4357] [3, 1709, 103657] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨728, certify 728 [2, 3, 17, 257] [3, 5, 35625409] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨741, certify 741 [2, 3, 4447] [3, 184544573] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨745, certify 745 [2, 3, 17, 263] [3, 5, 127, 293767] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨751, certify 751 [2, 3, 4507] [3, 11, 29, 594227] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨759, certify 759 [2, 3, 5, 911] [3, 131, 1477999] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨761, certify 761 [2, 3, 4567] [3, 151, 1289003] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨765, certify 765 [2, 3, 4591] [3, 5, 53, 742229] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨773, certify 773 [2, 3, 4639] [3, 5, 11, 97, 37643] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses13 : List {k : ℕ // witnessed k} := [
  ⟨786, certify 786 [2, 3, 53, 89] [3, 207636053] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨800, certify 800 [2, 3, 4801] [3, 5, 3851, 11171] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨805, certify 805 [2, 3, 4831] [3, 5, 43558873] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨808, certify 808 [2, 3, 13, 373] [3, 5, 43884097] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨814, certify 814 [2, 3, 5, 977] [3, 1301, 171169] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨815, certify 815 [2, 3, 67, 73] [3, 5, 31, 1440247] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨818, certify 818 [2, 3, 4909] [3, 5, 53, 193, 4397] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨819, certify 819 [2, 3, 5, 983] [3, 225434669] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨825, certify 825 [2, 3, 4951] [3, 5, 45749881] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨831, certify 831 [2, 3, 4987] [3, 79, 2937827] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨845, certify 845 [2, 3, 11, 461] [3, 5, 47994649] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨856, certify 856 [2, 3, 11, 467] [3, 79, 293, 10639] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses14 : List {k : ℕ // witnessed k} := [
  ⟨861, certify 861 [2, 3, 5167] [3, 11, 31, 730633] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨864, certify 864 [2, 3, 5, 17, 61] [3, 250884869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨871, certify 871 [2, 3, 5227] [3, 53, 1033, 4657] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨875, certify 875 [2, 3, 59, 89] [3, 5, 3203, 16067] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨903, certify 903 [2, 3, 5419] [3, 5, 54808489] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨905, certify 905 [2, 3, 5431] [3, 5, 11, 193, 25931] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨909, certify 909 [2, 3, 5, 1091] [3, 11, 73, 345823] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨916, certify 916 [2, 3, 23, 239] [3, 11, 25635343] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨926, certify 926 [2, 3, 5557] [3, 288178613] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨930, certify 930 [2, 3, 5581] [3, 5, 58134673] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨933, certify 933 [2, 3, 11, 509] [3, 5, 127, 460711] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨943, certify 943 [2, 3, 5659] [3, 5, 557, 107309] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses15 : List {k : ℕ // witnessed k} := [
  ⟨958, certify 958 [2, 3, 5749] [3, 5, 5573, 11069] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨973, certify 973 [2, 3, 5839] [3, 5, 563, 113027] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨975, certify 975 [2, 3, 5851] [3, 5, 11, 5808731] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1003, certify 1003 [2, 3, 13, 463] [3, 5, 67618249] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1006, certify 1006 [2, 3, 6037] [3, 59, 5764687] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1008, certify 1008 [2, 3, 23, 263] [3, 5, 11, 6208547] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1020, certify 1020 [2, 3, 6121] [3, 5, 69929569] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1021, certify 1021 [2, 3, 11, 557] [3, 131, 2674303] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1024, certify 1024 [2, 3, 5, 1229] [3, 29, 317, 38333] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1025, certify 1025 [2, 3, 6151] [3, 5, 4013, 17597] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1031, certify 1031 [2, 3, 23, 269] [3, 357229133] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1034, certify 1034 [2, 3, 5, 17, 73] [3, 701, 512569] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses16 : List {k : ℕ // witnessed k} := [
  ⟨1036, certify 1036 [2, 3, 6217] [3, 360702053] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1043, certify 1043 [2, 3, 11, 569] [3, 5, 5881, 12433] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1045, certify 1045 [2, 3, 6271] [3, 5, 179, 433, 947] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1046, certify 1046 [2, 3, 6277] [3, 6823, 53891] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1049, certify 1049 [2, 3, 5, 1259] [3, 97, 3812477] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1050, certify 1050 [2, 3, 6301] [3, 5, 3539, 20939] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1053, certify 1053 [2, 3, 71, 89] [3, 5, 29, 467, 5503] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1069, certify 1069 [2, 3, 5, 1283] [3, 149, 271, 9511] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1070, certify 1070 [2, 3, 6421] [3, 5, 11, 29, 149, 1619] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1071, certify 1071 [2, 3, 6427] [3, 385482893] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1074, certify 1074 [2, 3, 5, 1289] [3, 11, 35240479] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1084, certify 1084 [2, 3, 5, 1301] [3, 394896869] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses17 : List {k : ℕ // witnessed k} := [
  ⟨1091, certify 1091 [2, 3, 6547] [3, 107, 1109, 3371] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1098, certify 1098 [2, 3, 11, 599] [3, 5, 101, 193, 4157] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1108, certify 1108 [2, 3, 61, 109] [3, 5, 82514977] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1115, certify 1115 [2, 3, 6691] [3, 5, 467, 178931] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1118, certify 1118 [2, 3, 6709] [3, 5, 11, 7637363] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1123, certify 1123 [2, 3, 23, 293] [3, 5, 84764041] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1126, certify 1126 [2, 3, 29, 233] [3, 103, 127, 32573] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1133, certify 1133 [2, 3, 13, 523] [3, 5, 86280217] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1136, certify 1136 [2, 3, 17, 401] [3, 11, 53, 743891] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1139, certify 1139 [2, 3, 5, 1367] [3, 53, 1327, 6199] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1141, certify 1141 [2, 3, 41, 167] [3, 17291, 25303] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1144, certify 1144 [2, 3, 5, 1373] [3, 197, 491, 4547] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses18 : List {k : ℕ // witnessed k} := [
  ⟨1161, certify 1161 [2, 3, 6967] [3, 97, 4669949] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1195, certify 1195 [2, 3, 71, 101] [3, 5, 11, 8725499] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1199, certify 1199 [2, 3, 5, 1439] [3, 101, 4783369] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1203, certify 1203 [2, 3, 7219] [3, 5, 173, 241, 2333] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1216, certify 1216 [2, 3, 7297] [3, 14723, 33751] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1221, certify 1221 [2, 3, 17, 431] [3, 83, 6036271] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1228, certify 1228 [2, 3, 7369] [3, 5, 11, 751, 12269] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1239, certify 1239 [2, 3, 5, 1487] [3, 11, 46899079] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1244, certify 1244 [2, 3, 5, 1493] [3, 29, 17933161] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1251, certify 1251 [2, 3, 7507] [3, 79, 83, 80209] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1255, certify 1255 [2, 3, 17, 443] [3, 5, 105859753] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1256, certify 1256 [2, 3, 7537] [3, 29, 1931, 9467] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private def witnesses19 : List {k : ℕ // witnessed k} := [
  ⟨1266, certify 1266 [2, 3, 71, 107] [3, 538617173] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1270, certify 1270 [2, 3, 7621] [3, 5, 631, 171799] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1273, certify 1273 [2, 3, 7639] [3, 5, 29, 271, 13859] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1280, certify 1280 [2, 3, 7681] [3, 5, 31, 1777, 1999] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1281, certify 1281 [2, 3, 7687] [3, 551455133] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1291, certify 1291 [2, 3, 61, 127] [3, 193, 1489, 1949] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1300, certify 1300 [2, 3, 29, 269] [3, 5, 101, 967, 1163] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1305, certify 1305 [2, 3, 41, 191] [3, 5, 11, 79, 107, 1231] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩,
  ⟨1311, certify 1311 [2, 3, 7867] [3, 31, 1613, 11551] (by norm_num) (by decide) rfl rfl (by decide) (by decide) (by norm_num) (by norm_num) rfl⟩]

private def keys0 : List ℕ := [1, 3, 5, 6, 16, 19, 23, 26, 31, 33, 34, 45]
private theorem keysWitnessed0 : ∀ k ∈ keys0, witnessed k :=
  mapped_witnesses (L := witnesses0) rfl

private def keys1 : List ℕ := [55, 56, 59, 61, 69, 73, 83, 84, 86, 89, 91, 93]
private theorem keysWitnessed1 : ∀ k ∈ keys1, witnessed k :=
  mapped_witnesses (L := witnesses1) rfl

private def keys2 : List ℕ := [94, 96, 100, 101, 103, 108, 115, 121, 124, 133, 139, 145]
private theorem keysWitnessed2 : ∀ k ∈ keys2, witnessed k :=
  mapped_witnesses (L := witnesses2) rfl

private def keys3 : List ℕ := [146, 149, 150, 156, 161, 166, 168, 178, 180, 189, 195, 198]
private theorem keysWitnessed3 : ∀ k ∈ keys3, witnessed k :=
  mapped_witnesses (L := witnesses3) rfl

private def keys4 : List ℕ := [199, 203, 206, 216, 223, 224, 226, 233, 236, 243, 255, 259]
private theorem keysWitnessed4 : ∀ k ∈ keys4, witnessed k :=
  mapped_witnesses (L := witnesses4) rfl

private def keys5 : List ℕ := [264, 268, 271, 275, 276, 286, 289, 294, 303, 306, 311, 314]
private theorem keysWitnessed5 : ∀ k ∈ keys5, witnessed k :=
  mapped_witnesses (L := witnesses5) rfl

private def keys6 : List ℕ := [321, 324, 341, 348, 350, 356, 370, 380, 399, 401, 409, 411]
private theorem keysWitnessed6 : ∀ k ∈ keys6, witnessed k :=
  mapped_witnesses (L := witnesses6) rfl

private def keys7 : List ℕ := [416, 423, 425, 426, 433, 434, 436, 451, 453, 464, 465, 471]
private theorem keysWitnessed7 : ∀ k ∈ keys7, witnessed k :=
  mapped_witnesses (L := witnesses7) rfl

private def keys8 : List ℕ := [474, 475, 489, 490, 503, 506, 511, 518, 523, 525, 528, 530]
private theorem keysWitnessed8 : ∀ k ∈ keys8, witnessed k :=
  mapped_witnesses (L := witnesses8) rfl

private def keys9 : List ℕ := [531, 539, 544, 546, 548, 553, 555, 556, 565, 569, 570, 583]
private theorem keysWitnessed9 : ∀ k ∈ keys9, witnessed k :=
  mapped_witnesses (L := witnesses9) rfl

private def keys10 : List ℕ := [601, 608, 609, 616, 618, 623, 628, 639, 640, 643, 646, 661]
private theorem keysWitnessed10 : ∀ k ∈ keys10, witnessed k :=
  mapped_witnesses (L := witnesses10) rfl

private def keys11 : List ℕ := [671, 674, 675, 684, 686, 689, 691, 693, 696, 698, 699, 705]
private theorem keysWitnessed11 : ∀ k ∈ keys11, witnessed k :=
  mapped_witnesses (L := witnesses11) rfl

private def keys12 : List ℕ := [719, 720, 723, 726, 728, 741, 745, 751, 759, 761, 765, 773]
private theorem keysWitnessed12 : ∀ k ∈ keys12, witnessed k :=
  mapped_witnesses (L := witnesses12) rfl

private def keys13 : List ℕ := [786, 800, 805, 808, 814, 815, 818, 819, 825, 831, 845, 856]
private theorem keysWitnessed13 : ∀ k ∈ keys13, witnessed k :=
  mapped_witnesses (L := witnesses13) rfl

private def keys14 : List ℕ := [861, 864, 871, 875, 903, 905, 909, 916, 926, 930, 933, 943]
private theorem keysWitnessed14 : ∀ k ∈ keys14, witnessed k :=
  mapped_witnesses (L := witnesses14) rfl

private def keys15 : List ℕ := [958, 973, 975, 1003, 1006, 1008, 1020, 1021, 1024, 1025, 1031, 1034]
private theorem keysWitnessed15 : ∀ k ∈ keys15, witnessed k :=
  mapped_witnesses (L := witnesses15) rfl

private def keys16 : List ℕ := [1036, 1043, 1045, 1046, 1049, 1050, 1053, 1069, 1070, 1071, 1074, 1084]
private theorem keysWitnessed16 : ∀ k ∈ keys16, witnessed k :=
  mapped_witnesses (L := witnesses16) rfl

private def keys17 : List ℕ := [1091, 1098, 1108, 1115, 1118, 1123, 1126, 1133, 1136, 1139, 1141, 1144]
private theorem keysWitnessed17 : ∀ k ∈ keys17, witnessed k :=
  mapped_witnesses (L := witnesses17) rfl

private def keys18 : List ℕ := [1161, 1195, 1199, 1203, 1216, 1221, 1228, 1239, 1244, 1251, 1255, 1256]
private theorem keysWitnessed18 : ∀ k ∈ keys18, witnessed k :=
  mapped_witnesses (L := witnesses18) rfl

private def keys19 : List ℕ := [1266, 1270, 1273, 1280, 1281, 1291, 1300, 1305, 1311]
private theorem keysWitnessed19 : ∀ k ∈ keys19, witnessed k :=
  mapped_witnesses (L := witnesses19) rfl

private def witnessKeys : List ℕ :=
  keys0 ++ keys1 ++ keys2 ++ keys3 ++ keys4 ++ keys5 ++ keys6 ++ keys7 ++ keys8 ++ keys9 ++ keys10 ++ keys11 ++ keys12 ++ keys13 ++ keys14 ++ keys15 ++ keys16 ++ keys17 ++ keys18 ++ keys19

set_option maxHeartbeats 4000000 in
private theorem allKeysWitnessed : ∀ k ∈ witnessKeys, witnessed k := by
  unfold witnessKeys
  exact join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (join_witnesses (keysWitnessed0) keysWitnessed1) keysWitnessed2) keysWitnessed3) keysWitnessed4) keysWitnessed5) keysWitnessed6) keysWitnessed7) keysWitnessed8) keysWitnessed9) keysWitnessed10) keysWitnessed11) keysWitnessed12) keysWitnessed13) keysWitnessed14) keysWitnessed15) keysWitnessed16) keysWitnessed17) keysWitnessed18) keysWitnessed19
-- END GENERATED CERTIFICATES

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem lower : witnessKeys.toFinset.card = 237 := by
  rw [List.toFinset_card_of_nodup]
  · rfl
  · have hc : witnessKeys.IsChain (· < ·) := by decide
    have hp := (List.isChain_iff_pairwise (R := fun a b : ℕ => a < b)).mp hc
    exact hp.imp (fun h => ne_of_lt h)

end A300984FiniteNine

open A300984FiniteNine

theorem OMA.solution : OMA.R_oeis_a300984_R1_H2_R1.H1 := by
  classical
  let G : Finset ℕ := (range (Nat.sqrt (10^9/4)+1)).filter fun p ↦
    p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ 10^9 ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))
  change G.card < 2 * (G.filter isA082539).card
  let f : ℕ ↪ ℕ := ⟨fun k => 12*k+1, by intro x y h; dsimp at h; omega⟩
  have sqrt_eq : Nat.sqrt (10^9/4) + 1 = 15812 := by
    rw [show (10^9/4 : ℕ) = 15811*15811 + 12279 by decide,
      Nat.sqrt_add_eq 15811 (by decide)]
  have hu : G.card ≤ 466 := by
    rw [← upper, ← card_map (s := (range 1318).filter (fun k => screened k)) f]
    apply card_le_card
    intro p hp
    have hG := mem_filter.mp hp
    have hlt : p < 15812 := by
      have h := mem_range.mp hG.1
      rw [sqrt_eq] at h
      exact h
    obtain ⟨hres, hprime, _⟩ := hG.2
    have hEq : 12 * (p / 12) + 1 = p := by omega
    apply mem_map.mpr
    exact ⟨p/12, mem_filter.mpr ⟨mem_range.mpr (by omega),
      prime_passes (k := p/12) (by rwa [hEq])⟩, hEq⟩
  have hl : 237 ≤ (G.filter isA082539).card := by
    rw [← lower, ← card_map (s := witnessKeys.toFinset) f]
    apply card_le_card
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hp
    have hgood := allKeysWitnessed k (List.mem_toFinset.mp hk)
    have hkb : k < 1318 := by
      obtain ⟨_, hb, _⟩ := hgood
      by_contra! h
      have h1 : 15817 ≤ 12*k+1 := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 := Nat.mul_le_mul_left 4 h2
      norm_num at h3
      rw [pow_two] at hb
      exact (by omega : False)
    change (12*k+1) ∈ G.filter isA082539
    let p := 12*k+1
    change p ∈ G.filter isA082539
    obtain ⟨hprime, hbound, hs, ht, hh⟩ := hgood
    change p.Prime at hprime
    change 4*p^2 ≤ 10^9 at hbound
    change Squarefree (3*(1+p)) at hs
    change Squarefree (7 * (1+p+p^2) - 3*(1+p)) at ht
    change checkDivisors p = true at hh
    have hplt : p < 15812 := by dsimp [p]; omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by rw [sqrt_eq]; exact hplt),
      by dsimp [p]; omega, hprime, 2, 2, le_rfl, le_rfl, by norm_num; exact hbound, hs, ?_⟩,
      hprime, noSmaller hplt hh⟩
    norm_num [Finset.sum_range_succ]
    exact ht
  omega

