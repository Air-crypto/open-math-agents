import OMAStatements.S_arxiv_2503_18574
import Mathlib

namespace TangWitness
open OMA.S_arxiv_2503_18574

/-- Exact rows of the bounded overpartition recurrence through weight 64. The checked transitions below validate every entry independently of their generation. -/
private def r0 : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def r1 : Array ℤ := #[1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
private def r2 : Array ℤ := #[1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128]
private def r5 : Array ℤ := #[1,2,4,6,8,12,16,22,28,34,42,50,60,70,80,92,104,118,132,146,162,178,196,214,232,252,272,294,316,338,362,386,412,438,464,492,520,550,580,610,642,674,708,742,776,812,848,886,924,962,1002,1042,1084,1126,1168,1212,1256,1302,1348,1394,1442,1490,1540,1590,1640]
private def r7 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,54,66,84,102,126,152,180,214,248,290,334,384,440,498,564,632,708,790,878,974,1074,1182,1296,1418,1548,1686,1832,1986,2148,2318,2498,2686,2886,3094,3312,3540,3776,4026,4284,4556,4838,5130,5436,5750,6080,6420,6774,7142,7520,7914,8318,8738,9172,9620,10084]
private def r10 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,70,92,114,142,176,212,262,312,374,444,520,616,714,832,960,1100,1266,1438,1638,1852,2086,2352,2630,2944,3278,3640,4042,4464,4930,5424,5954,6534,7142,7804,8504,9248,10054,10896,11804,12760,13770,14856,15986,17196,18464,19798,21222,22700,24274,25916,27638,29464,31356,33360]
private def r11 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,122,154,192,236,294,360,438,528,632,758,902,1068,1256,1468,1714,1994,2310,2664,3058,3504,4004,4560,5178,5856,6610,7444,8362,9372,10470,11678,12998,14438,16008,17704,19550,21548,23712,26052,28566,31280,34198,37336,40706,44310,48174,52304,56718,61432,66450,71800,77492,83544]
private def r13 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,158,200,248,310,384,470,576,696,842,1014,1212,1448,1714,2026,2386,2794,3268,3802,4412,5108,5888,6778,7772,8890,10148,11544,13112,14850,16782,18930,21298,23924,26816,29998,33504,37340,41552,46158,51186,56682,62656,69166,76238,83910,92236,101238,110980,121502,132852,145096,158268]
private def r14 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,322,400,494,608,744,906,1098,1324,1592,1906,2274,2704,3198,3772,4434,5196,6072,7072,8218,9520,11002,12684,14584,16732,19150,21872,24922,28338,32160,36424,41178,46464,52336,58844,66050,74018,82810,92500,103166,114892,127762,141872,157322,174220,192678,212820,234772,258664]
private def r17 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,502,620,760,930,1130,1372,1656,1990,2386,2848,3390,4020,4754,5604,6584,7718,9022,10516,12230,14188,16420,18960,21846,25120,28818,32998,37712,43012,48970,55652,63136,71500,80840,91258,102846,115732,130038,145896,163454,182868,204314,227960,254014,282692,314208,348812]
private def r19 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,942,1146,1396,1688,2038,2450,2932,3502,4164,4946,5852,6904,8126,9534,11164,13038,15194,17664,20488,23718,27396,31586,36342,41740,47848,54750,62544,71320,81200,92296,104746,118690,134288,151718,171164,192836,216952,243762,273524,306530,343096,383548,428264]
private def r22 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1150,1404,1700,2054,2474,2964,3550,4228,5030,5964,7048,8318,9782,11484,13446,15706,18312,21296,24726,28644,33122,38228,44036,50648,58138,66636,76244,87096,99348,113138,128666,146104,165670,187608,212152,239600,270246,304424,342506,384880,431992,484304]
private def r23 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1708,2066,2490,2988,3582,4276,5094,6048,7160,8462,9974,11732,13766,16114,18824,21944,25534,29652,34370,39764,45924,52950,60950,70044,80364,92060,105300,120270,137170,156228,177682,201816,228932,259356,293462,331636,374326,422016,475232,534564]
private def r25 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2070,2498,3000,3598,4300,5126,6096,7224,8546,10086,11876,13958,16362,19144,22352,26046,30300,35178,40772,47172,54486,62838,72348,83180,95478,109436,125258,143158,163408,186258,212036,241076,273740,310470,351696,397934,449740,507708,572532]
private def r26 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3610,4316,5150,6128,7272,8610,10170,11988,14102,16554,19392,22672,26454,30812,35826,41580,48180,55734,64374,74236,85484,98294,112856,129400,148158,169416,193466,220652,251352,285964,324966,368852,418190,473604,535768,605448]
private def r29 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5158,6140,7288,8634,10202,12036,14166,16638,19504,22816,26646,31060,36146,41988,48692,56382,65182,75244,86732,99830,114744,131704,150974,172836,197610,225656,257368,293186,333602,379160,430458,488164,553012,625820]
private def r31 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8646,10218,12060,14198,16686,19568,22900,26758,31204,36338,42236,49012,56790,65694,75892,87540,100838,115992,133240,152862,175140,200426,229076,261512,298190,339618,386384,439098,498482,565296,640404]
private def r34 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10222,12068,14210,16702,19592,22932,26806,31268,36422,42348,49156,56982,65942,76212,87948,101350,116640,134048,153870,176388,201962,230964,263816,301006,343038,390528,444102,504498,572520,649044]
private def r35 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14218,16714,19608,22956,26838,31316,36486,42432,49268,57126,66134,76460,88268,101758,117152,134696,154678,177396,203210,232500,265704,303310,345854,393948,448246,509502,578536,656268]
private def r37 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16718,19616,22968,26854,31340,36518,42480,49332,57210,66246,76604,88460,102006,117472,135104,155190,178044,204018,233508,266952,304846,347742,396252,451062,512922,582680,661272]
private def r38 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26866,31356,36542,42512,49380,57274,66330,76716,88604,102198,117720,135424,155598,178556,204666,234316,267960,306094,349278,398140,453366,515738,586100,665416]
private def r41 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36550,42524,49396,57298,66362,76764,88668,102282,117832,135568,155790,178804,204986,234724,268472,306742,350086,399148,454614,517274,587988,667720]
private def r43 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57310,66378,76788,88700,102330,117896,135652,155902,178948,205178,234972,268792,307150,350598,399796,455422,518282,589236,669256]
private def r46 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66382,76796,88712,102346,117920,135684,155950,179012,205262,235084,268936,307342,350846,400116,455830,518794,589884,670064]
private def r47 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88720,102358,117936,135708,155982,179060,205326,235168,269048,307486,351038,400364,456150,519202,590396,670712]
private def r49 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102362,117944,135720,155998,179084,205358,235216,269112,307570,351150,400508,456342,519450,590716,671120]
private def r50 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156010,179100,205382,235248,269160,307634,351234,400620,456486,519642,590964,671440]
private def r53 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205390,235260,269176,307658,351266,400668,456550,519726,591076,671584]
private def r55 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205392,235264,269184,307670,351282,400692,456582,519774,591140,671668]
private def r58 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205392,235264,269184,307672,351286,400700,456594,519790,591164,671700]
private def r59 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205392,235264,269184,307672,351288,400704,456602,519802,591180,671724]
private def r61 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205392,235264,269184,307672,351288,400704,456604,519806,591188,671736]
private def r62 : Array ℤ := #[1,2,4,6,8,12,16,24,32,42,56,72,96,124,160,204,256,324,404,504,624,768,944,1152,1408,1710,2072,2502,3008,3612,4320,5160,6144,7296,8648,10224,12072,14220,16720,19620,22976,26868,31360,36552,42528,49404,57312,66384,76800,88722,102364,117948,135728,156012,179104,205392,235264,269184,307672,351288,400704,456604,519808,591192,671744]
private def cert (i : ℕ) : Array ℤ := (#[r0,r1,r2,r2,r2,r5,r5,r7,r7,r7,r10,r11,r11,r13,r14,r14,r14,r17,r17,r19,r19,r19,r22,r23,r23,r25,r26,r26,r26,r29,r29,r31,r31,r31,r34,r35,r35,r37,r38,r38,r38,r41,r41,r43,r43,r43,r46,r47,r47,r49,r50,r50,r50,r53,r53,r55,r55,r55,r58,r59,r59,r61,r62,r62,r62] : Array (Array ℤ))[i]!

private theorem tail_sum (f : ℕ → ℤ) (d n : ℕ) (hd : 0<d) :
    (∑ i ∈ Finset.range ((n+d)/d), f (n+d-(i+1)*d)) =
    f n + ∑ i ∈ Finset.range (n/d), f (n-(i+1)*d) := by
  rw [Nat.add_div_right _ hd,Finset.sum_range_succ']
  simp only [zero_add,one_mul,Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_one_mul]
  congr 1
  omega

private theorem quick (m n : ℕ) : countUpTo (m+1) n = countUpTo m n +
    (if (m+1)%4≠0 ∧ (m+1)%3≠0 ∧ m+1≤n then
       countUpTo m (n-(m+1)) + countUpTo (m+1) (n-(m+1)) else 0) := by
  by_cases ha : (m+1)%4≠0 ∧ (m+1)%3≠0
  · by_cases hle : m+1≤n
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hle
      rw [if_pos ⟨ha.1,ha.2,by omega⟩]
      simp only [Nat.add_sub_cancel]
      rw [countUpTo,if_pos ha,tail_sum _ _ _ (by omega),countUpTo.eq_2,if_pos ha]
      ring
    · rw [if_neg (by tauto),countUpTo,if_pos ha,Nat.div_eq_of_lt (by omega)]
      simp
  · rw [if_neg (by tauto),countUpTo,if_neg ha,add_zero]

private def checkedStep (d : ℕ) (old new : Array ℤ) : Prop :=
  ∀ n : Fin 65, new[n.val]! = old[n.val]! +
    (if d%4≠0 ∧ d%3≠0 ∧ d≤n then old[n.val-d]! + new[n.val-d]! else 0)

private instance (d : ℕ) (old new : Array ℤ) : Decidable (checkedStep d old new) :=
  inferInstanceAs (Decidable (∀ _n : Fin 65, _))

private theorem check0 : checkedStep 1 r0 r1 := by decide
private theorem check1 : checkedStep 2 r1 r2 := by decide
private theorem check2 : checkedStep 3 r2 r2 := by decide
private theorem check3 : checkedStep 4 r2 r2 := by decide
private theorem check4 : checkedStep 5 r2 r5 := by decide
private theorem check5 : checkedStep 6 r5 r5 := by decide
private theorem check6 : checkedStep 7 r5 r7 := by decide
private theorem check7 : checkedStep 8 r7 r7 := by decide
private theorem check8 : checkedStep 9 r7 r7 := by decide
private theorem check9 : checkedStep 10 r7 r10 := by decide
private theorem check10 : checkedStep 11 r10 r11 := by decide
private theorem check11 : checkedStep 12 r11 r11 := by decide
private theorem check12 : checkedStep 13 r11 r13 := by decide
private theorem check13 : checkedStep 14 r13 r14 := by decide
private theorem check14 : checkedStep 15 r14 r14 := by decide
private theorem check15 : checkedStep 16 r14 r14 := by decide
private theorem check16 : checkedStep 17 r14 r17 := by decide
private theorem check17 : checkedStep 18 r17 r17 := by decide
private theorem check18 : checkedStep 19 r17 r19 := by decide
private theorem check19 : checkedStep 20 r19 r19 := by decide
private theorem check20 : checkedStep 21 r19 r19 := by decide
private theorem check21 : checkedStep 22 r19 r22 := by decide
private theorem check22 : checkedStep 23 r22 r23 := by decide
private theorem check23 : checkedStep 24 r23 r23 := by decide
private theorem check24 : checkedStep 25 r23 r25 := by decide
private theorem check25 : checkedStep 26 r25 r26 := by decide
private theorem check26 : checkedStep 27 r26 r26 := by decide
private theorem check27 : checkedStep 28 r26 r26 := by decide
private theorem check28 : checkedStep 29 r26 r29 := by decide
private theorem check29 : checkedStep 30 r29 r29 := by decide
private theorem check30 : checkedStep 31 r29 r31 := by decide
private theorem check31 : checkedStep 32 r31 r31 := by decide
private theorem check32 : checkedStep 33 r31 r31 := by decide
private theorem check33 : checkedStep 34 r31 r34 := by decide
private theorem check34 : checkedStep 35 r34 r35 := by decide
private theorem check35 : checkedStep 36 r35 r35 := by decide
private theorem check36 : checkedStep 37 r35 r37 := by decide
private theorem check37 : checkedStep 38 r37 r38 := by decide
private theorem check38 : checkedStep 39 r38 r38 := by decide
private theorem check39 : checkedStep 40 r38 r38 := by decide
private theorem check40 : checkedStep 41 r38 r41 := by decide
private theorem check41 : checkedStep 42 r41 r41 := by decide
private theorem check42 : checkedStep 43 r41 r43 := by decide
private theorem check43 : checkedStep 44 r43 r43 := by decide
private theorem check44 : checkedStep 45 r43 r43 := by decide
private theorem check45 : checkedStep 46 r43 r46 := by decide
private theorem check46 : checkedStep 47 r46 r47 := by decide
private theorem check47 : checkedStep 48 r47 r47 := by decide
private theorem check48 : checkedStep 49 r47 r49 := by decide
private theorem check49 : checkedStep 50 r49 r50 := by decide
private theorem check50 : checkedStep 51 r50 r50 := by decide
private theorem check51 : checkedStep 52 r50 r50 := by decide
private theorem check52 : checkedStep 53 r50 r53 := by decide
private theorem check53 : checkedStep 54 r53 r53 := by decide
private theorem check54 : checkedStep 55 r53 r55 := by decide
private theorem check55 : checkedStep 56 r55 r55 := by decide
private theorem check56 : checkedStep 57 r55 r55 := by decide
private theorem check57 : checkedStep 58 r55 r58 := by decide
private theorem check58 : checkedStep 59 r58 r59 := by decide
private theorem check59 : checkedStep 60 r59 r59 := by decide
private theorem check60 : checkedStep 61 r59 r61 := by decide
private theorem check61 : checkedStep 62 r61 r62 := by decide
private theorem check62 : checkedStep 63 r62 r62 := by decide
private theorem check63 : checkedStep 64 r62 r62 := by decide

private theorem allRows (m : Fin 64) : checkedStep (m.val+1) (cert m) (cert (m.val+1)) := by
  fin_cases m
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63

private theorem value (m n : ℕ) (hm : m≤64) (hn : n<65) :
    (cert m)[n]! = countUpTo m n := by
  induction m generalizing n with
  | zero =>
    have base : ∀ a : Fin 65, r0[a.val]! = (if a.val=0 then 1 else 0) := by decide
    exact base ⟨n,hn⟩
  | succ m ih =>
    induction n using Nat.strong_induction_on with
    | h n ind =>
      have e := allRows ⟨m,by omega⟩ ⟨n,hn⟩
      change (cert (m+1))[n]! = (cert m)[n]! + (if (m+1)%4≠0 ∧ (m+1)%3≠0 ∧ m+1≤n then (cert m)[n-(m+1)]! + (cert (m+1))[n-(m+1)]! else 0) at e
      rw [e,quick,ih n (by omega) hn]
      split <;> try rfl
      rename_i ha
      rw [ih _ (by omega) (by omega),ind _ (by omega) (by omega)]

private theorem table : (cert 16)[16]! = 256 ∧ (cert 32)[32]! = 6144 ∧ (cert 64)[64]! = 671744 := by decide

private theorem no_scalar (c : ℤ)
    (h1 : Int.ModEq 512 (overpartitionCount 32-c*overpartitionCount 16+c-1) 0)
    (h2 : Int.ModEq 512 (overpartitionCount 64-c*overpartitionCount 32+c-1) 0) : False := by
  unfold overpartitionCount at h1 h2
  rw [← value 32 32 (by decide) (by decide),← value 16 16 (by decide) (by decide),table.1,table.2.1] at h1
  rw [← value 64 64 (by decide) (by decide),← value 32 32 (by decide) (by decide),table.2.2,table.2.1] at h2
  /- Modulo 512 the two equations require c congruent to 257 and 1. -/
  unfold Int.ModEq at h1 h2
  omega

private theorem even_rows (m n : ℕ) (hn : 0<n) : Even (countUpTo m n) := by
  induction m with
  | zero => simp [countUpTo,hn.ne']
  | succ m ih =>
    rw [countUpTo]
    split
    · exact ih.add (even_two_mul _)
    · exact ih

theorem odd_expression {c : ℤ} (hc : Even c) (u v : ℕ) (hu : 0<u) :
    Odd (overpartitionCount u - c * overpartitionCount v + c - 1) := by
  have hh := ((even_rows u u hu).sub (hc.mul_right (overpartitionCount v))).add hc
  obtain ⟨x,hx⟩ := hh
  change Odd (countUpTo u u - c*overpartitionCount v+c-1)
  exact ⟨x-1, by omega⟩

theorem impossible {c : ℤ}
    (h : ∀ n : ℕ, Int.ModEq (2^(7*(1:ℕ)+12)) (overpartitionCount (2^(1+4)*n) -
      c*overpartitionCount (2^(1+3)*n)+c-1) 0) : False := by
  have h1 := (h 1).of_dvd (show (512:ℤ) ∣ 2^(7*(1:ℕ)+12) by decide)
  have h2 := (h 2).of_dvd (show (512:ℤ) ∣ 2^(7*(1:ℕ)+12) by decide)
  exact no_scalar c h1 h2

end TangWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro h
  obtain ⟨c,_,_,hc⟩ := h 1 (by decide)
  exact TangWitness.impossible hc
