import OMAStatements.S_oeis_a064224

namespace OMA.R_oeis_a064224_R2

open scoped BigOperators

private theorem between_squares {q z : ℤ} (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hlo : (q-1)^2 < z^2) (hhi : z^2 < q^2) : False := by
  by_cases h : q ≤ z
  · have hm : q*q ≤ z*z := mul_le_mul h h hq hz
    nlinarith
  · have hzq : z ≤ q-1 := by omega
    have hm : z*z ≤ (q-1)*(q-1) := mul_le_mul hzq hzq hz (hz.trans hzq)
    nlinarith

private theorem length4 (x y : ℕ) (hx : 1 < x) :
    x*(x+1) ≠ ∏ i ∈ Finset.range 4, (y+i) := by
  intro h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at h
  have he : (y^2+3*y+1)^2 = y*(y+1)*(y+2)*(y+3)+1 := by ring
  have he' : (y^2+3*y+1)^2 = x*(x+1)+1 := by omega
  have hz : ((y : ℤ)^2+3*y+1)^2 = (x : ℤ)*((x : ℤ)+1)+1 := by exact_mod_cast he'
  have hxp : (0 : ℤ) < x := by exact_mod_cast (show 0 < x by omega)
  apply between_squares (q := (x : ℤ)+1) (z := (y : ℤ)^2+3*y+1) (by positivity) (by positivity)
  · nlinarith
  · nlinarith


private theorem long6 (y z : ℤ) (hy : 32 ≤ y) (hz : 0 ≤ z) :
    8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) ≠ (8 * z)^2 := by
  intro h
  let t : ℤ := y - 32
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 654603
        + 57062 * t
        + 1656 * t^2
        + 16 * t^3
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) := by
    have hh : 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) - (q - 1)^2 =
        408540
        + 61960 * t
        + 2556 * t^2
        + 32 * t^3 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 408540
        + 61960 * t
        + 2556 * t^2
        + 32 * t^3 := by positivity
    omega
  have hi : 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) < q^2 := by
    have hh : q^2 - 8^2 * (4 * ∏ i ∈ Finset.range 6, (y + i) + 1) =
        900665
        + 52164 * t
        + 756 * t^2 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 900665
        + 52164 * t
        + 756 * t^2 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small6 : ∀ i : Fin 32, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 6, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 6, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length6 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 6, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 6, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 32
  · have hs := small6 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 6, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long6 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 32 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 6, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long8 (y z : ℤ) (hy : 6 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 6
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 14408
        + 6460 * t
        + 1062 * t^2
        + 76 * t^3
        + 2 * t^4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) - (q - 1)^2 =
        5712
        + 8056 * t
        + 1868 * t^2
        + 152 * t^3
        + 4 * t^4 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 5712
        + 8056 * t
        + 1868 * t^2
        + 152 * t^3
        + 4 * t^4 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 8, (y + i) + 1) =
        23103
        + 4864 * t
        + 256 * t^2 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 23103
        + 4864 * t
        + 256 * t^2 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small8 : ∀ i : Fin 6, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 8, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 8, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length8 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 8, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 8, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 6
  · have hs := small8 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 8, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long8 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 6 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 8, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long12 (y z : ℤ) (hy : 90 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 90
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 1511283252321
        + 95074085853 * t
        + 2491456733 * t^2
        + 34812042 * t^3
        + 273536 * t^4
        + 1146 * t^5
        + 2 * t^6
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) - (q - 1)^2 =
        134816537601
        + 69140105280 * t
        + 3081685111 * t^2
        + 56349966 * t^3
        + 512323 * t^4
        + 2292 * t^5
        + 4 * t^6 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 134816537601
        + 69140105280 * t
        + 3081685111 * t^2
        + 56349966 * t^3
        + 512323 * t^4
        + 2292 * t^5
        + 4 * t^6 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 12, (y + i) + 1) =
        2887749967040
        + 121008066426 * t
        + 1901228355 * t^2
        + 13274118 * t^3
        + 34749 * t^4 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 2887749967040
        + 121008066426 * t
        + 1901228355 * t^2
        + 13274118 * t^3
        + 34749 * t^4 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small12 : ∀ i : Fin 90, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 12, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 12, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length12 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 12, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 12, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 90
  · have hs := small12 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 12, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long12 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 90 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 12, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring


private theorem long16 (y z : ℤ) (hy : 1440 ≤ y) (hz : 0 ≤ z) :
    1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) ≠ (1 * z)^2 := by
  intro h
  let t : ℤ := y - 1440
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 38544370417670426129372032
        + 213028041948956016679200 * t
        + 515098188936664984760 * t^2
        + 711712498082429880 * t^3
        + 614608482543522 * t^4
        + 339681466800 * t^5
        + 117334180 * t^6
        + 23160 * t^7
        + 2 * t^8
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) := by
    have hh : 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) - (q - 1)^2 =
        229736417475702663735040
        + 107467875490987770753600 * t
        + 479955380136665946480 * t^2
        + 916580809996007280 * t^3
        + 966602849259332 * t^4
        + 606792463200 * t^5
        + 226312520 * t^6
        + 46320 * t^7
        + 4 * t^8 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 229736417475702663735040
        + 107467875490987770753600 * t
        + 479955380136665946480 * t^2
        + 916580809996007280 * t^3
        + 966602849259332 * t^4
        + 606792463200 * t^5
        + 226312520 * t^6
        + 46320 * t^7
        + 4 * t^8 := by positivity
    omega
  have hi : 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) < q^2 := by
    have hh : q^2 - 1^2 * (4 * ∏ i ∈ Finset.range 16, (y + i) + 1) =
        76859004417865149595009023
        + 318588208406924262604800 * t
        + 550240997736664023040 * t^2
        + 506844186168852480 * t^3
        + 262614115827712 * t^4
        + 72570470400 * t^5
        + 8355840 * t^6 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 76859004417865149595009023
        + 318588208406924262604800 * t
        + 550240997736664023040 * t^2
        + 506844186168852480 * t^3
        + 262614115827712 * t^4
        + 72570470400 * t^5
        + 8355840 * t^6 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem small16 : ∀ i : Fin 1440, 1 < i.val →
    (Nat.sqrt (4 * (∏ j ∈ Finset.range 16, ((i : ℕ) + j)) + 1))^2 ≠
      4 * (∏ j ∈ Finset.range 16, ((i : ℕ) + j)) + 1 := by
  decide +kernel

private theorem length16 (x y : ℕ) (hy : 1 < y) :
    x * (x + 1) ≠ ∏ i ∈ Finset.range 16, (y + i) := by
  intro h
  have he : (2*x + 1)^2 = 4 * (∏ j ∈ Finset.range 16, (y + j)) + 1 := by
    linear_combination 4*h
  by_cases hb : y < 1440
  · have hs := small16 ⟨y,hb⟩ hy
    change (Nat.sqrt (4 * (∏ j ∈ Finset.range 16, (y+j)) + 1))^2 ≠ _ at hs
    rw [← he, Nat.sqrt_eq'] at hs
    exact hs rfl
  · have hn := long16 (y : ℤ) (2*(x : ℤ)+1) (by exact_mod_cast (show 1440 ≤ y by omega)) (by positivity)
    have he' : (2*(x : ℤ)+1)^2 = 4 * (∏ j ∈ Finset.range 16, ((y : ℤ) + j)) + 1 := by exact_mod_cast he
    apply hn
    rw [← he']
    ring



private theorem long20 (y z : ℤ) (hy : 56150 ≤ y) (hz : 0 ≤ z) :
    4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) ≠ (4 * z)^2 := by
  intro h
  let t : ℤ := y - 56150
  have ht : 0 ≤ t := by dsimp [t]; omega
  let q : ℤ := 2496446649256593560568350846392019007703339211325
        + 444527938385398427627788580605083769894320645 * t
        + 35619543291519767452320980974205304386983 * t^2
        + 1691351410825295408958554457087073900 * t^3
        + 52704617914106434149957784376440 * t^4
        + 1126177082548005075013317220 * t^5
        + 16710991132767527293684 * t^6
        + 170036019261394000 * t^7
        + 1135400197160 * t^8
        + 4492760 * t^9
        + 8 * t^10
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have lo : (q - 1)^2 < 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) := by
    have hh : 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) - (q - 1)^2 =
        811797615466194180662778602269600349401367040
        + 177926819983810665985021129328254061573360040 * t
        + 26919751252292573596093136298210612914591 * t^2
        + 1804364854438703581174612825476729050 * t^3
        + 70278537259272429532107616687255 * t^4
        + 1751912406661589905773634440 * t^5
        + 28966442603001148137368 * t^6
        + 317404255986888000 * t^7
        + 2220346369320 * t^8
        + 8985520 * t^9
        + 16 * t^10 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 811797615466194180662778602269600349401367040
        + 177926819983810665985021129328254061573360040 * t
        + 26919751252292573596093136298210612914591 * t^2
        + 1804364854438703581174612825476729050 * t^3
        + 70278537259272429532107616687255 * t^4
        + 1751912406661589905773634440 * t^5
        + 28966442603001148137368 * t^6
        + 317404255986888000 * t^7
        + 2220346369320 * t^8
        + 8985520 * t^9
        + 16 * t^10 := by positivity
    omega
  have hi : 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) < q^2 := by
    have hh : q^2 - 4^2 * (4 * ∏ i ∈ Finset.range 20, (y + i) + 1) =
        4992081500897720926956038914181768415057277055609
        + 711129056786986189270556031881913478215281250 * t
        + 44319335330746961308548825650199995859375 * t^2
        + 1578337967211887236742496088697418750 * t^3
        + 35130698568940438767807952065625 * t^4
        + 500441758434420244253000000 * t^5
        + 4455539662533906450000 * t^6
        + 22667782535900000 * t^7
        + 50454025000 * t^8 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
      dsimp [q, t]
      ring
    have hpos : (0 : ℤ) < 4992081500897720926956038914181768415057277055609
        + 711129056786986189270556031881913478215281250 * t
        + 44319335330746961308548825650199995859375 * t^2
        + 1578337967211887236742496088697418750 * t^3
        + 35130698568940438767807952065625 * t^4
        + 500441758434420244253000000 * t^5
        + 4455539662533906450000 * t^6
        + 22667782535900000 * t^7
        + 50454025000 * t^8 := by positivity
    omega
  rw [h] at lo hi
  exact between_squares hq (by positivity) lo hi

private theorem length20_large (x y : ℕ) (hy : 56150 ≤ y) :
    x*(x+1) ≠ ∏ i ∈ Finset.range 20, (y+i) := by
  intro h
  have he : (2*x+1)^2 = 4 * (∏ j ∈ Finset.range 20, (y+j)) + 1 := by
    linear_combination 4*h
  have he' : (2*(x : ℤ)+1)^2 =
      4 * (∏ j ∈ Finset.range 20, ((y : ℤ) + j)) + 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_prod] using hc
  have hiy : (56150 : ℤ) ≤ (y : ℤ) := Int.ofNat_le.mpr hy
  have hiz : (0 : ℤ) ≤ 2*(x : ℤ)+1 := by omega
  have he2 : 4^2 * (4 * (∏ j ∈ Finset.range 20, ((y : ℤ) + j)) + 1) =
      (4*(2*(x : ℤ)+1))^2 := by
    rw [← he']
    ring
  exact (long20 (y : ℤ) (2*(x : ℤ)+1) hiy hiz) he2


/-- For prime modulus p congruent to 2 modulo 3, a consecutive
block beginning at 1 or 2 modulo p and ending at -1 modulo p cannot be a product of two consecutive
integers. -/
theorem wilson_obstruction (p x y s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hs : s = 1 ∨ s = 2) (hy : y ≡ s [MOD p]) :
    x*(x+1) ≠ ∏ i ∈ Finset.range (p-s), (y+i) := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hy' := (ZMod.natCast_eq_natCast_iff y s p).mpr hy
  have hh : (x : ZMod p) * ((x : ZMod p) + 1) =
      ∏ i ∈ Finset.range (p-s), ((y : ZMod p) + i) := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using hcast
  have hpw : (∏ i ∈ Finset.range (p-s), ((y : ZMod p) + i)) = -1 := by
    rw [hy']
    suffices hg : (∏ i ∈ Finset.range (p-s), ((s : ZMod p) + i)) =
        ((p-1).factorial : ZMod p) by
      exact hg.trans (ZMod.wilsons_lemma p)
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
    rcases hs with rfl | rfl
    · apply Finset.prod_congr rfl
      intro j _
      simp only [Nat.cast_one, add_comm]
    · rw [show p - 1 = (p-2)+1 by omega, Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_add, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      apply Finset.prod_congr rfl
      intro j _
      ring
  let a : ZMod p := x
  have ha : a^2+a+1=0 := by
    have hx : a*(a+1) = -1 := hh.trans hpw
    linear_combination hx
  have h3 : a^3 = 1 := by linear_combination (a-1)*ha
  have hn : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have hf := ZMod.pow_card_sub_one_eq_one hn
  have he : p-1 = 3*((p-1)/3)+1 := by omega
  conv at hf => lhs; congr; rfl; rw [he]
  simp [pow_add, pow_mul, h3] at hf
  rw [hf] at ha
  have hc : ((3:ℕ) : ZMod p) = 0 := by norm_num at ha ⊢; exact ha
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hc
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

/-- Odd block lengths after excluding the Wilson residue. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → Odd k → ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+2).Prime ∧ (k+2)%3 = 2 ∧ y ≡ 2 [MOD k+2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

/-- The even case after the explicit complete-length and Wilson exclusions. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → Even k → k ∉ ({4,6,8,12,16} : Finset ℕ) →
    ∀ x y : ℕ, 1 < x → 1 < y →
      (k = 20 → y < 56150) →
      ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
      x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064224.main := by
  intro hodd heven k hk x y hx hy
  by_cases ho : Odd k
  · by_cases hmod : (k+2).Prime ∧ (k+2)%3 = 2 ∧ y ≡ 2 [MOD k+2]
    · simpa using wilson_obstruction (k+2) x y 2 hmod.1 (by omega) hmod.2.1 (Or.inr rfl) hmod.2.2
    · exact hodd k hk ho x y hx hy hmod
  by_cases small : k ∈ ({4,6,8,12,16} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at small
    rcases small with h | h | h | h | h <;> subst k
    · exact length4 x y hx
    · exact length6 x y hy
    · exact length8 x y hy
    · exact length12 x y hy
    · exact length16 x y hy
  by_cases hmod : (k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]
  · simpa using wilson_obstruction (k+1) x y 1 hmod.1 (by omega) hmod.2.1 (Or.inl rfl) hmod.2.2
  by_cases h20 : k = 20 ∧ 56150 ≤ y
  · obtain ⟨rfl, hb⟩ := h20
    exact length20_large x y hb
  exact heven k hk (Nat.not_odd_iff_even.mp ho) small x y hx hy (by omega) hmod

/-- The remaining odd and even assertions are jointly equivalent to the original. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a064224.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨fun k hk _ x y hx hy _ => h k hk x y hx hy, fun k hk _ _ x y hx hy _ _ => h k hk x y hx hy⟩
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_oeis_a064224_R2
