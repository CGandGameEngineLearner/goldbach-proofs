import Conjectures.TriangleLogSaving.Lp01.PData
import Conjectures.TriangleLogSaving.Lp01.PProbe

namespace LP01
namespace Families

def splitAt (v : ℕ) (l r : ℕ → ℕ) (j : ℕ) : ℕ := cond (Nat.blt j v) (l j) (r j)

def section71664 : ℕ → ℕ :=
  (splitAt 2026133
   (splitAt 1113749
    (splitAt 437943
     (splitAt 227843
      (splitAt 82929 (fun _ => 0) (fun _ => 4))
      (splitAt 234273 (fun _ => 6) (splitAt 278108 (fun _ => 10) (fun _ => 9))))
     (splitAt 565208
      (splitAt 452933 (fun _ => 26) (fun _ => 48))
      (splitAt 575834 (fun _ => 0) (splitAt 633399 (fun _ => 16) (fun _ => 20)))))
    (splitAt 1523673
     (splitAt 1266783
      (splitAt 1170099 (fun _ => 40) (fun _ => 44))
      (splitAt 1320683 (fun _ => 0) (splitAt 1396523 (fun _ => 14) (fun _ => 16))))
     (splitAt 1799793
      (splitAt 1562349 (fun _ => 22) (fun _ => 26))
      (splitAt 1858358 (fun _ => 28) (splitAt 2018994 (fun _ => 34) (fun _ => 38))))))
   (splitAt 11757459
    (splitAt 4089699
     (splitAt 2586173
      (splitAt 2102333 (fun _ => 44) (fun _ => 48))
      (splitAt 2665278 (fun _ => 24) (splitAt 2712708 (fun _ => 42) (fun _ => 48))))
     (splitAt 10572623
      (splitAt 4102313 (fun _ => 36) (fun _ => 48))
      (splitAt 10595879 (fun _ => 42) (splitAt 11475473 (fun _ => 48) (fun _ => 22)))))
    (splitAt 12521058
     (splitAt 11963058
      (splitAt 11882988 (fun _ => 0) (fun _ => 48))
      (splitAt 12174654 (fun _ => 2) (splitAt 12443123 (fun _ => 48) (fun _ => 0))))
     (splitAt 13678929
      (splitAt 13124799 (fun _ => 48) (splitAt 13151663 (fun _ => 16) (fun _ => 48)))
      (splitAt 13857459 (fun _ => 34) (splitAt 16079049 (fun _ => 48) (fun _ => 0)))))))
def section17467634 : ℕ → ℕ :=
  (splitAt 44400078
   (splitAt 31760663
    (splitAt 20515458
     (splitAt 18756768
      (splitAt 18269424 (fun _ => 16) (fun _ => 9))
      (splitAt 20100059 (fun _ => 22) (splitAt 20426144 (fun _ => 18) (fun _ => 36))))
     (splitAt 29113343
      (splitAt 21534854 (fun _ => 14) (fun _ => 42))
      (splitAt 31357244 (fun _ => 32) (splitAt 31609083 (fun _ => 38) (fun _ => 40)))))
    (splitAt 36250788
     (splitAt 33288593
      (splitAt 31828253 (fun _ => 44) (fun _ => 0))
      (splitAt 33429429 (fun _ => 32) (splitAt 35849193 (fun _ => 14) (fun _ => 28))))
     (splitAt 40529073
      (splitAt 37529469 (fun _ => 26) (fun _ => 2))
      (splitAt 42911283 (fun _ => 34) (splitAt 43087833 (fun _ => 8) (fun _ => 16))))))
   (splitAt 56240699
    (splitAt 49965113
     (splitAt 45656574
      (splitAt 44653133 (fun _ => 0) (fun _ => 14))
      (splitAt 47133669 (fun _ => 8) (splitAt 49025669 (fun _ => 0) (fun _ => 46))))
     (splitAt 52956209
      (splitAt 51266093 (fun _ => 38) (fun _ => 0))
      (splitAt 53298929 (fun _ => 22) (splitAt 55526994 (fun _ => 20) (fun _ => 0)))))
    (splitAt 62390183
     (splitAt 57760239
      (splitAt 56471114 (fun _ => 16) (fun _ => 30))
      (splitAt 59396853 (fun _ => 0) (splitAt 61770534 (fun _ => 18) (fun _ => 14))))
     (splitAt 64280634
      (splitAt 62461658 (fun _ => 5) (splitAt 63734669 (fun _ => 36) (fun _ => 18)))
      (splitAt 66496728 (fun _ => 34) (splitAt 66615474 (fun _ => 2) (fun _ => 42)))))))
def section67427889 : ℕ → ℕ :=
  (splitAt 93468174
   (splitAt 79193489
    (splitAt 73314309
     (splitAt 70994424
      (splitAt 70142534 (fun _ => 11) (fun _ => 5))
      (splitAt 72300029 (fun _ => 18) (splitAt 72642533 (fun _ => 28) (fun _ => 0))))
     (splitAt 74865093
      (splitAt 74338548 (fun _ => 26) (fun _ => 2))
      (splitAt 76619564 (fun _ => 32) (splitAt 76684043 (fun _ => 18) (fun _ => 16)))))
    (splitAt 87001553
     (splitAt 84883608
      (splitAt 83489313 (fun _ => 2) (fun _ => 0))
      (splitAt 84991179 (fun _ => 36) (splitAt 86383988 (fun _ => 14) (fun _ => 0))))
     (splitAt 89777354
      (splitAt 87773649 (fun _ => 2) (fun _ => 4))
      (splitAt 91289504 (fun _ => 26) (splitAt 92817578 (fun _ => 2) (fun _ => 34))))))
   (splitAt 103950249
    (splitAt 100980479
     (splitAt 95536679
      (splitAt 93564543 (fun _ => 0) (fun _ => 16))
      (splitAt 100258694 (fun _ => 14) (splitAt 100346804 (fun _ => 26) (fun _ => 34))))
     (splitAt 101556399
      (splitAt 101367338 (fun _ => 12) (fun _ => 16))
      (splitAt 101748624 (fun _ => 2) (splitAt 102722004 (fun _ => 16) (fun _ => 20)))))
    (splitAt 108159359
     (splitAt 105392403
      (splitAt 104840099 (fun _ => 26) (fun _ => 40))
      (splitAt 106337798 (fun _ => 26) (splitAt 107800964 (fun _ => 42) (fun _ => 0))))
     (splitAt 111692378
      (splitAt 110966588 (fun _ => 28) (splitAt 111181313 (fun _ => 36) (fun _ => 30)))
      (splitAt 111708179 (fun _ => 14) (splitAt 113445813 (fun _ => 44) (fun _ => 2)))))))
def section116715638 : ℕ → ℕ :=
  (splitAt 142004364
   (splitAt 127043123
    (splitAt 120978783
     (splitAt 119099388
      (splitAt 116871029 (fun _ => 30) (fun _ => 16))
      (splitAt 120638273 (fun _ => 2) (splitAt 120923028 (fun _ => 36) (fun _ => 10))))
     (splitAt 122219703
      (splitAt 122006523 (fun _ => 18) (fun _ => 12))
      (splitAt 123849614 (fun _ => 0) (splitAt 124835174 (fun _ => 2) (fun _ => 40)))))
    (splitAt 135003804
     (splitAt 129554724
      (splitAt 128714429 (fun _ => 24) (fun _ => 4))
      (splitAt 131503043 (fun _ => 38) (splitAt 132764643 (fun _ => 16) (fun _ => 0))))
     (splitAt 137110838
      (splitAt 136509503 (fun _ => 16) (fun _ => 32))
      (splitAt 138102818 (fun _ => 42) (splitAt 141329349 (fun _ => 48) (fun _ => 18))))))
   (splitAt 150838833
    (splitAt 146693874
     (splitAt 143811549
      (splitAt 142738904 (fun _ => 0) (fun _ => 16))
      (splitAt 144937793 (fun _ => 2) (splitAt 144945449 (fun _ => 12) (fun _ => 2))))
     (splitAt 147904418
      (splitAt 147059028 (fun _ => 16) (fun _ => 8))
      (splitAt 148097003 (fun _ => 2) (splitAt 148843674 (fun _ => 18) (fun _ => 0)))))
    (splitAt 155954559
     (splitAt 151701704
      (splitAt 151200854 (fun _ => 38) (fun _ => 24))
      (splitAt 152319239 (fun _ => 12) (splitAt 152565299 (fun _ => 38) (fun _ => 44))))
     (splitAt 160327829
      (splitAt 157413783 (fun _ => 12) (splitAt 158256324 (fun _ => 2) (fun _ => 16)))
      (splitAt 160330728 (fun _ => 0) (splitAt 160538333 (fun _ => 32) (fun _ => 16)))))))
def section165836813 : ℕ → ℕ :=
  (splitAt 180718668
   (splitAt 174820499
    (splitAt 169917759
     (splitAt 167144768
      (splitAt 166181813 (fun _ => 20) (fun _ => 10))
      (splitAt 168170669 (fun _ => 32) (splitAt 169307523 (fun _ => 14) (fun _ => 2))))
     (splitAt 170568528
      (splitAt 170532668 (fun _ => 24) (fun _ => 0))
      (splitAt 173367744 (fun _ => 22) (splitAt 174027453 (fun _ => 2) (fun _ => 42)))))
    (splitAt 176595678
     (splitAt 175658273
      (splitAt 175000508 (fun _ => 32) (fun _ => 16))
      (splitAt 175822203 (fun _ => 12) (splitAt 176151824 (fun _ => 0) (fun _ => 24))))
     (splitAt 179448623
      (splitAt 179150153 (fun _ => 26) (fun _ => 7))
      (splitAt 179722268 (fun _ => 0) (splitAt 180123489 (fun _ => 18) (fun _ => 32))))))
   (splitAt 192152354
    (splitAt 184734513
     (splitAt 182033133
      (splitAt 181934379 (fun _ => 18) (fun _ => 34))
      (splitAt 182399564 (fun _ => 18) (splitAt 184154619 (fun _ => 32) (fun _ => 12))))
     (splitAt 190253634
      (splitAt 186724724 (fun _ => 24) (fun _ => 12))
      (splitAt 191213633 (fun _ => 0) (splitAt 191690408 (fun _ => 46) (fun _ => 2)))))
    (splitAt 204698459
     (splitAt 196093079
      (splitAt 195568944 (fun _ => 24) (fun _ => 44))
      (splitAt 197985228 (fun _ => 36) (splitAt 203399373 (fun _ => 0) (fun _ => 2))))
     (splitAt 210965909
      (splitAt 208796469 (fun _ => 42) (splitAt 209775678 (fun _ => 38) (fun _ => 12)))
      (splitAt 211360524 (fun _ => 20) (splitAt 212378924 (fun _ => 16) (fun _ => 34)))))))
def section213326703 : ℕ → ℕ :=
  (splitAt 231128433
   (splitAt 225802689
    (splitAt 219929049
     (splitAt 215502464
      (splitAt 214143783 (fun _ => 16) (fun _ => 26))
      (splitAt 216203909 (fun _ => 38) (splitAt 218368383 (fun _ => 16) (fun _ => 10))))
     (splitAt 221294619
      (splitAt 220458509 (fun _ => 30) (fun _ => 0))
      (splitAt 221468259 (fun _ => 48) (splitAt 224454083 (fun _ => 10) (fun _ => 2)))))
    (splitAt 228935109
     (splitAt 227017494
      (splitAt 226052778 (fun _ => 32) (fun _ => 16))
      (splitAt 227569958 (fun _ => 40) (splitAt 228900033 (fun _ => 30) (fun _ => 32))))
     (splitAt 229597688
      (splitAt 229305648 (fun _ => 36) (fun _ => 34))
      (splitAt 230525999 (fun _ => 48) (splitAt 231030653 (fun _ => 12) (fun _ => 44))))))
   (splitAt 243451649
    (splitAt 236588354
     (splitAt 235152419
      (splitAt 231420483 (fun _ => 12) (fun _ => 48))
      (splitAt 235928628 (fun _ => 12) (splitAt 236120213 (fun _ => 32) (fun _ => 36))))
     (splitAt 237759608
      (splitAt 237048648 (fun _ => 24) (fun _ => 12))
      (splitAt 239009624 (fun _ => 28) (splitAt 241348109 (fun _ => 2) (fun _ => 42)))))
    (splitAt 248669423
     (splitAt 244277439
      (splitAt 243902328 (fun _ => 12) (fun _ => 28))
      (splitAt 245585183 (fun _ => 24) (splitAt 245630684 (fun _ => 30) (fun _ => 18))))
     (splitAt 252445148
      (splitAt 249078573 (fun _ => 44) (splitAt 251404493 (fun _ => 20) (fun _ => 0)))
      (splitAt 253662323 (fun _ => 12) (splitAt 253821603 (fun _ => 48) (fun _ => 32)))))))
def section255637004 : ℕ → ℕ :=
  (splitAt 276328689
   (splitAt 268627328
    (splitAt 264408858
     (splitAt 261949749
      (splitAt 259218768 (fun _ => 16) (fun _ => 24))
      (splitAt 262349969 (fun _ => 2) (splitAt 262800174 (fun _ => 0) (fun _ => 14))))
     (splitAt 267437643
      (splitAt 267413319 (fun _ => 46) (fun _ => 12))
      (splitAt 267914768 (fun _ => 18) (splitAt 268190468 (fun _ => 26) (fun _ => 14)))))
    (splitAt 272346368
     (splitAt 268741209
      (splitAt 268631283 (fun _ => 18) (fun _ => 2))
      (splitAt 271292814 (fun _ => 46) (splitAt 271407344 (fun _ => 2) (fun _ => 12))))
     (splitAt 273735369
      (splitAt 272865693 (fun _ => 40) (fun _ => 2))
      (splitAt 273827904 (fun _ => 26) (splitAt 275688074 (fun _ => 18) (fun _ => 40))))))
   (splitAt 285794738
    (splitAt 280555518
     (splitAt 277875203
      (splitAt 276618129 (fun _ => 0) (fun _ => 48))
      (splitAt 279284103 (fun _ => 12) (splitAt 279563039 (fun _ => 0) (fun _ => 42))))
     (splitAt 283783049
      (splitAt 282699099 (fun _ => 32) (fun _ => 9))
      (splitAt 285170309 (fun _ => 48) (splitAt 285274404 (fun _ => 34) (fun _ => 42)))))
    (splitAt 291480198
     (splitAt 286995233
      (splitAt 285818013 (fun _ => 2) (fun _ => 22))
      (splitAt 288981233 (fun _ => 2) (splitAt 289363779 (fun _ => 20) (fun _ => 44))))
     (splitAt 297791298
      (splitAt 294595553 (fun _ => 18) (splitAt 296596179 (fun _ => 20) (fun _ => 30)))
      (splitAt 298539518 (fun _ => 46) (splitAt 300244053 (fun _ => 2) (fun _ => 14)))))))
def section300290484 : ℕ → ℕ :=
  (splitAt 335484104
   (splitAt 316655439
    (splitAt 309383064
     (splitAt 302258348
      (splitAt 301418184 (fun _ => 18) (fun _ => 34))
      (splitAt 307415358 (fun _ => 0) (splitAt 308853353 (fun _ => 18) (fun _ => 46))))
     (splitAt 311609673
      (splitAt 310373868 (fun _ => 0) (fun _ => 44))
      (splitAt 311913593 (fun _ => 8) (splitAt 314981294 (fun _ => 20) (fun _ => 2)))))
    (splitAt 325853199
     (splitAt 322311959
      (splitAt 319393818 (fun _ => 22) (fun _ => 28))
      (splitAt 323080944 (fun _ => 20) (splitAt 323642298 (fun _ => 30) (fun _ => 0))))
     (splitAt 332778063
      (splitAt 327896753 (fun _ => 14) (splitAt 328245104 (fun _ => 12) (fun _ => 0)))
      (splitAt 333187689 (fun _ => 36) (splitAt 333910983 (fun _ => 0) (fun _ => 20))))))
   (splitAt 344608173
    (splitAt 341769099
     (splitAt 338162624
      (splitAt 336064643 (fun _ => 6) (fun _ => 16))
      (splitAt 340007094 (fun _ => 2) (splitAt 340454478 (fun _ => 0) (fun _ => 2))))
     (splitAt 341966328
      (splitAt 341812779 (fun _ => 12) (fun _ => 0))
      (splitAt 342372249 (fun _ => 18) (splitAt 343150638 (fun _ => 20) (fun _ => 42)))))
    (splitAt 350084009
     (splitAt 346779368
      (splitAt 346000169 (fun _ => 12) (fun _ => 48))
      (splitAt 347124734 (fun _ => 14) (splitAt 349188894 (fun _ => 10) (fun _ => 2))))
     (splitAt 353606699
      (splitAt 350623403 (fun _ => 40) (splitAt 350680248 (fun _ => 0) (fun _ => 38)))
      (splitAt 354656288 (fun _ => 30) (splitAt 354901538 (fun _ => 18) (fun _ => 44)))))))
def section356087624 : ℕ → ℕ :=
  (splitAt 389627009
   (splitAt 378719934
    (splitAt 371092773
     (splitAt 358032474
      (splitAt 356431658 (fun _ => 36) (fun _ => 12))
      (splitAt 365775473 (fun _ => 44) (splitAt 369546198 (fun _ => 22) (fun _ => 2))))
     (splitAt 373059374
      (splitAt 371528168 (fun _ => 20) (fun _ => 0))
      (splitAt 378320978 (fun _ => 38) (splitAt 378611133 (fun _ => 40) (fun _ => 2)))))
    (splitAt 382638363
     (splitAt 380621738
      (splitAt 379353783 (fun _ => 16) (fun _ => 32))
      (splitAt 380803913 (fun _ => 38) (splitAt 381101663 (fun _ => 16) (fun _ => 32))))
     (splitAt 385435118
      (splitAt 384718709 (fun _ => 38) (fun _ => 22))
      (splitAt 385790823 (fun _ => 32) (splitAt 387852498 (fun _ => 0) (fun _ => 2))))))
   (splitAt 397673684
    (splitAt 394065648
     (splitAt 393494498
      (splitAt 391167833 (fun _ => 44) (fun _ => 14))
      (splitAt 393859869 (fun _ => 0) (splitAt 393998768 (fun _ => 16) (fun _ => 24))))
     (splitAt 395631644
      (splitAt 394082148 (fun _ => 46) (fun _ => 34))
      (splitAt 395718309 (fun _ => 32) (splitAt 396106809 (fun _ => 48) (fun _ => 2)))))
    (splitAt 402207813
     (splitAt 400311989
      (splitAt 398307753 (fun _ => 12) (fun _ => 2))
      (splitAt 401249123 (fun _ => 20) (splitAt 401446008 (fun _ => 34) (fun _ => 22))))
     (splitAt 404431139
      (splitAt 404166144 (fun _ => 16) (splitAt 404420553 (fun _ => 20) (fun _ => 36)))
      (splitAt 410953704 (fun _ => 2) (splitAt 411157229 (fun _ => 14) (fun _ => 0)))))))
def section411279474 : ℕ → ℕ :=
  (splitAt 444208013
   (splitAt 429351704
    (splitAt 415699323
     (splitAt 414097268
      (splitAt 414050324 (fun _ => 34) (fun _ => 4))
      (splitAt 414441039 (fun _ => 24) (splitAt 414975734 (fun _ => 28) (fun _ => 0))))
     (splitAt 425506443
      (splitAt 416832654 (fun _ => 32) (fun _ => 24))
      (splitAt 428807964 (fun _ => 22) (splitAt 429282014 (fun _ => 0) (fun _ => 9)))))
    (splitAt 435283884
     (splitAt 433596588
      (splitAt 429471198 (fun _ => 2) (fun _ => 18))
      (splitAt 434167743 (fun _ => 26) (splitAt 434949774 (fun _ => 5) (fun _ => 24))))
     (splitAt 440914859
      (splitAt 438289149 (fun _ => 14) (fun _ => 28))
      (splitAt 442584548 (fun _ => 18) (splitAt 443028654 (fun _ => 16) (fun _ => 8))))))
   (splitAt 461395029
    (splitAt 452828058
     (splitAt 447223863
      (splitAt 445743989 (fun _ => 22) (fun _ => 2))
      (splitAt 447872534 (fun _ => 16) (splitAt 448092563 (fun _ => 9) (fun _ => 2))))
     (splitAt 460328559
      (splitAt 456686538 (fun _ => 0) (fun _ => 36))
      (splitAt 460687988 (fun _ => 20) (splitAt 461048313 (fun _ => 14) (fun _ => 0)))))
    (splitAt 468300303
     (splitAt 462977004
      (splitAt 462584208 (fun _ => 20) (fun _ => 12))
      (splitAt 463655369 (fun _ => 40) (splitAt 467863193 (fun _ => 20) (fun _ => 2))))
     (splitAt 472377033
      (splitAt 470176749 (fun _ => 12) (splitAt 471542759 (fun _ => 20) (fun _ => 26)))
      (splitAt 472495508 (fun _ => 12) (splitAt 473024508 (fun _ => 16) (fun _ => 20)))))))
def section474712184 : ℕ → ℕ :=
  (splitAt 502285494
   (splitAt 485700159
    (splitAt 479539818
     (splitAt 476663714
      (splitAt 474900438 (fun _ => 40) (fun _ => 16))
      (splitAt 476814888 (fun _ => 22) (splitAt 477677748 (fun _ => 20) (fun _ => 0))))
     (splitAt 480917609
      (splitAt 480017858 (fun _ => 30) (fun _ => 24))
      (splitAt 481046678 (fun _ => 12) (splitAt 482386604 (fun _ => 36) (fun _ => 18)))))
    (splitAt 494272119
     (splitAt 487618523
      (splitAt 487102754 (fun _ => 2) (fun _ => 10))
      (splitAt 488144538 (fun _ => 12) (splitAt 490029458 (fun _ => 2) (fun _ => 14))))
     (splitAt 496459698
      (splitAt 494950139 (fun _ => 32) (fun _ => 8))
      (splitAt 500517134 (fun _ => 34) (splitAt 501548658 (fun _ => 40) (fun _ => 12))))))
   (splitAt 516483144
    (splitAt 508616834
     (splitAt 507599589
      (splitAt 503302224 (fun _ => 18) (fun _ => 0))
      (splitAt 507705209 (fun _ => 10) (splitAt 508325948 (fun _ => 42) (fun _ => 48))))
     (splitAt 510624959
      (splitAt 509562338 (fun _ => 26) (fun _ => 38))
      (splitAt 514127703 (fun _ => 2) (splitAt 515467778 (fun _ => 20) (fun _ => 22)))))
    (splitAt 521472894
     (splitAt 517629849
      (splitAt 517132238 (fun _ => 0) (fun _ => 18))
      (splitAt 519251163 (fun _ => 0) (splitAt 519745469 (fun _ => 4) (fun _ => 20))))
     (splitAt 526564554
      (splitAt 524117963 (fun _ => 2) (splitAt 525186888 (fun _ => 22) (fun _ => 16)))
      (splitAt 527649528 (fun _ => 6) (splitAt 527829864 (fun _ => 28) (fun _ => 18)))))))
def section529390659 : ℕ → ℕ :=
  (splitAt 568626494
   (splitAt 544106994
    (splitAt 533663139
     (splitAt 530153619
      (splitAt 529738659 (fun _ => 42) (fun _ => 40))
      (splitAt 531625479 (fun _ => 0) (splitAt 532795029 (fun _ => 46) (fun _ => 38))))
     (splitAt 537215744
      (splitAt 536240063 (fun _ => 2) (fun _ => 20))
      (splitAt 540377483 (fun _ => 11) (splitAt 540952683 (fun _ => 20) (fun _ => 34)))))
    (splitAt 557559338
     (splitAt 554745798
      (splitAt 549019788 (fun _ => 20) (fun _ => 32))
      (splitAt 556028463 (fun _ => 14) (splitAt 556396869 (fun _ => 32) (fun _ => 2))))
     (splitAt 565766108
      (splitAt 560103408 (fun _ => 0) (splitAt 561567573 (fun _ => 24) (fun _ => 22)))
      (splitAt 566809689 (fun _ => 2) (splitAt 568119288 (fun _ => 8) (fun _ => 16))))))
   (splitAt 584803188
    (splitAt 579894348
     (splitAt 575882988
      (splitAt 574055214 (fun _ => 18) (fun _ => 14))
      (splitAt 578225484 (fun _ => 0) (splitAt 579487398 (fun _ => 16) (fun _ => 2))))
     (splitAt 582044748
      (splitAt 580095338 (fun _ => 22) (fun _ => 26))
      (splitAt 583700399 (fun _ => 36) (splitAt 584751773 (fun _ => 26) (fun _ => 32)))))
    (splitAt 588442899
     (splitAt 587713599
      (splitAt 587571434 (fun _ => 12) (fun _ => 9))
      (splitAt 588270744 (fun _ => 44) (splitAt 588358734 (fun _ => 36) (fun _ => 2))))
     (splitAt 593492604
      (splitAt 590058828 (fun _ => 5) (splitAt 592232373 (fun _ => 22) (fun _ => 42)))
      (splitAt 593721513 (fun _ => 40) (splitAt 594751463 (fun _ => 14) (fun _ => 4)))))))
def section595817859 : ℕ → ℕ :=
  (splitAt 612964853
   (splitAt 602208108
    (splitAt 598739118
     (splitAt 596236674
      (splitAt 595864859 (fun _ => 11) (fun _ => 32))
      (splitAt 597059348 (fun _ => 36) (splitAt 597080309 (fun _ => 38) (fun _ => 18))))
     (splitAt 599684864
      (splitAt 599370014 (fun _ => 0) (fun _ => 16))
      (splitAt 600799593 (fun _ => 14) (splitAt 601959479 (fun _ => 16) (fun _ => 22)))))
    (splitAt 605075319
     (splitAt 604440923
      (splitAt 602717159 (fun _ => 18) (fun _ => 16))
      (splitAt 604836113 (fun _ => 18) (splitAt 605004069 (fun _ => 14) (fun _ => 30))))
     (splitAt 607617864
      (splitAt 606031109 (fun _ => 36) (fun _ => 44))
      (splitAt 610997268 (fun _ => 0) (splitAt 611816424 (fun _ => 16) (fun _ => 20))))))
   (splitAt 627683168
    (splitAt 619727609
     (splitAt 615844913
      (splitAt 613755023 (fun _ => 16) (fun _ => 8))
      (splitAt 617008074 (fun _ => 2) (splitAt 619281143 (fun _ => 14) (fun _ => 16))))
     (splitAt 621157649
      (splitAt 620719134 (fun _ => 2) (fun _ => 36))
      (splitAt 622587009 (fun _ => 20) (splitAt 625495068 (fun _ => 2) (fun _ => 40)))))
    (splitAt 636308883
     (splitAt 632402988
      (splitAt 631194464 (fun _ => 2) (fun _ => 14))
      (splitAt 633940799 (fun _ => 44) (splitAt 634502054 (fun _ => 22) (fun _ => 2))))
     (splitAt 640685784
      (splitAt 639552128 (fun _ => 20) (splitAt 639864804 (fun _ => 0) (fun _ => 32)))
      (splitAt 643162889 (fun _ => 38) (splitAt 643528139 (fun _ => 5) (fun _ => 2)))))))
def section644456913 : ℕ → ℕ :=
  (splitAt 681574278
   (splitAt 658687713
    (splitAt 652502993
     (splitAt 648626823
      (splitAt 647442434 (fun _ => 12) (fun _ => 18))
      (splitAt 648638393 (fun _ => 40) (splitAt 650328873 (fun _ => 36) (fun _ => 0))))
     (splitAt 656411733
      (splitAt 654245939 (fun _ => 14) (fun _ => 42))
      (splitAt 656765468 (fun _ => 44) (splitAt 657439239 (fun _ => 18) (fun _ => 12)))))
    (splitAt 664696044
     (splitAt 660809639
      (splitAt 658730928 (fun _ => 2) (fun _ => 7))
      (splitAt 661045704 (fun _ => 18) (splitAt 663483774 (fun _ => 0) (fun _ => 14))))
     (splitAt 671009759
      (splitAt 668500614 (fun _ => 0) (fun _ => 16))
      (splitAt 677724038 (fun _ => 24) (splitAt 677870204 (fun _ => 12) (fun _ => 42))))))
   (splitAt 690404129
    (splitAt 682948154
     (splitAt 682055183
      (splitAt 681587169 (fun _ => 0) (fun _ => 38))
      (splitAt 682552724 (fun _ => 2) (splitAt 682615029 (fun _ => 38) (fun _ => 16))))
     (splitAt 688250399
      (splitAt 683306369 (fun _ => 0) (fun _ => 44))
      (splitAt 688948073 (fun _ => 36) (splitAt 689781864 (fun _ => 0) (fun _ => 18)))))
    (splitAt 696196904
     (splitAt 692424588
      (splitAt 690682134 (fun _ => 40) (fun _ => 2))
      (splitAt 693212354 (fun _ => 34) (splitAt 695102163 (fun _ => 20) (fun _ => 12))))
     (splitAt 699763218
      (splitAt 696393969 (fun _ => 0) (splitAt 697284873 (fun _ => 14) (fun _ => 0)))
      (splitAt 702230778 (fun _ => 46) (splitAt 703204938 (fun _ => 24) (fun _ => 2)))))))
def section703403834 : ℕ → ℕ :=
  (splitAt 731607923
   (splitAt 716173994
    (splitAt 710551434
     (splitAt 703812888
      (splitAt 703511723 (fun _ => 28) (fun _ => 0))
      (splitAt 705537698 (fun _ => 42) (splitAt 706060674 (fun _ => 0) (fun _ => 12))))
     (splitAt 714780689
      (splitAt 714114399 (fun _ => 34) (fun _ => 0))
      (splitAt 714995654 (fun _ => 44) (splitAt 715847958 (fun _ => 22) (fun _ => 26)))))
    (splitAt 727257048
     (splitAt 717206534
      (splitAt 716881254 (fun _ => 46) (fun _ => 34))
      (splitAt 724318469 (fun _ => 12) (splitAt 725767028 (fun _ => 18) (fun _ => 38))))
     (splitAt 729423749
      (splitAt 727955729 (fun _ => 14) (fun _ => 0))
      (splitAt 729884738 (fun _ => 20) (splitAt 731054753 (fun _ => 18) (fun _ => 2))))))
   (splitAt 743847914
    (splitAt 735578459
     (splitAt 732320909
      (splitAt 731632073 (fun _ => 14) (fun _ => 26))
      (splitAt 734642508 (fun _ => 0) (splitAt 735215444 (fun _ => 16) (fun _ => 32))))
     (splitAt 736792718
      (splitAt 735950084 (fun _ => 44) (fun _ => 0))
      (splitAt 738544058 (fun _ => 22) (splitAt 739473348 (fun _ => 40) (fun _ => 18)))))
    (splitAt 750233579
     (splitAt 746554323
      (splitAt 743869508 (fun _ => 36) (fun _ => 34))
      (splitAt 747502553 (fun _ => 0) (splitAt 749108304 (fun _ => 12) (fun _ => 18))))
     (splitAt 752916693
      (splitAt 750684933 (fun _ => 42) (splitAt 752084639 (fun _ => 32) (fun _ => 22)))
      (splitAt 752937323 (fun _ => 0) (splitAt 753107243 (fun _ => 16) (fun _ => 18)))))))
def section755893409 : ℕ → ℕ :=
  (splitAt 783698048
   (splitAt 763910103
    (splitAt 759210638
     (splitAt 756880499
      (splitAt 756318143 (fun _ => 16) (fun _ => 14))
      (splitAt 757947663 (fun _ => 40) (splitAt 757968983 (fun _ => 0) (fun _ => 18))))
     (splitAt 761109993
      (splitAt 760593689 (fun _ => 12) (fun _ => 16))
      (splitAt 762720833 (fun _ => 22) (splitAt 763837919 (fun _ => 20) (fun _ => 14)))))
    (splitAt 774864459
     (splitAt 766390373
      (splitAt 764944884 (fun _ => 40) (fun _ => 12))
      (splitAt 769316798 (fun _ => 2) (splitAt 772972484 (fun _ => 46) (fun _ => 5))))
     (splitAt 775186419
      (splitAt 775010553 (fun _ => 36) (splitAt 775154298 (fun _ => 0) (fun _ => 4)))
      (splitAt 778524303 (fun _ => 18) (splitAt 782962278 (fun _ => 32) (fun _ => 20))))))
   (splitAt 797759643
    (splitAt 787859543
     (splitAt 785064254
      (splitAt 784481499 (fun _ => 2) (fun _ => 18))
      (splitAt 785513148 (fun _ => 12) (splitAt 786090158 (fun _ => 18) (fun _ => 2))))
     (splitAt 792481524
      (splitAt 791178939 (fun _ => 22) (fun _ => 18))
      (splitAt 794278968 (fun _ => 36) (splitAt 795366684 (fun _ => 34) (fun _ => 12)))))
    (splitAt 806425209
     (splitAt 799530134
      (splitAt 798960104 (fun _ => 18) (fun _ => 30))
      (splitAt 801752249 (fun _ => 34) (splitAt 804891588 (fun _ => 11) (fun _ => 44))))
     (splitAt 808235703
      (splitAt 806663484 (fun _ => 11) (splitAt 807554783 (fun _ => 22) (fun _ => 0)))
      (splitAt 809908799 (fun _ => 12) (splitAt 810496544 (fun _ => 14) (fun _ => 0)))))))
def section811847309 : ℕ → ℕ :=
  (splitAt 835366959
   (splitAt 822837894
    (splitAt 817393374
     (splitAt 812008104
      (splitAt 811928394 (fun _ => 2) (fun _ => 4))
      (splitAt 813538154 (fun _ => 0) (splitAt 815054984 (fun _ => 40) (fun _ => 36))))
     (splitAt 820113884
      (splitAt 819755949 (fun _ => 18) (fun _ => 0))
      (splitAt 821133143 (fun _ => 22) (splitAt 822303053 (fun _ => 2) (fun _ => 22)))))
    (splitAt 831290103
     (splitAt 826690064
      (splitAt 825921339 (fun _ => 18) (fun _ => 16))
      (splitAt 830353743 (fun _ => 18) (splitAt 830911058 (fun _ => 22) (fun _ => 0))))
     (splitAt 833506874
      (splitAt 833401604 (fun _ => 26) (fun _ => 12))
      (splitAt 834071754 (fun _ => 34) (splitAt 834595913 (fun _ => 2) (fun _ => 6))))))
   (splitAt 844358709
    (splitAt 839337039
     (splitAt 838045934
      (splitAt 836955459 (fun _ => 0) (fun _ => 12))
      (splitAt 838249794 (fun _ => 26) (splitAt 838857674 (fun _ => 36) (fun _ => 2))))
     (splitAt 840282993
      (splitAt 839912504 (fun _ => 28) (fun _ => 2))
      (splitAt 840789894 (fun _ => 0) (splitAt 841472994 (fun _ => 16) (fun _ => 12)))))
    (splitAt 848924573
     (splitAt 844884728
      (splitAt 844873379 (fun _ => 36) (fun _ => 0))
      (splitAt 847424379 (fun _ => 38) (splitAt 847455378 (fun _ => 18) (fun _ => 12))))
     (splitAt 852227474
      (splitAt 851134988 (fun _ => 16) (splitAt 851319404 (fun _ => 34) (fun _ => 24)))
      (splitAt 853653528 (fun _ => 14) (splitAt 853663494 (fun _ => 28) (fun _ => 18)))))))
def section854007644 : ℕ → ℕ :=
  (splitAt 877847324
   (splitAt 867928719
    (splitAt 862655484
     (splitAt 855472058
      (splitAt 855272453 (fun _ => 26) (fun _ => 36))
      (splitAt 856247009 (fun _ => 40) (splitAt 858024003 (fun _ => 18) (fun _ => 2))))
     (splitAt 865576994
      (splitAt 863688098 (fun _ => 48) (fun _ => 26))
      (splitAt 865923938 (fun _ => 40) (splitAt 867559683 (fun _ => 14) (fun _ => 42)))))
    (splitAt 869440908
     (splitAt 868520408
      (splitAt 868447263 (fun _ => 14) (fun _ => 38))
      (splitAt 868894784 (fun _ => 12) (splitAt 869192739 (fun _ => 40) (fun _ => 42))))
     (splitAt 873597174
      (splitAt 872044164 (fun _ => 12) (fun _ => 26))
      (splitAt 874081973 (fun _ => 40) (splitAt 877810964 (fun _ => 42) (fun _ => 18))))))
   (splitAt 895120959
    (splitAt 887521703
     (splitAt 880368804
      (splitAt 879152528 (fun _ => 24) (fun _ => 30))
      (splitAt 883288788 (fun _ => 34) (splitAt 885805923 (fun _ => 36) (fun _ => 20))))
     (splitAt 890895143
      (splitAt 887845529 (fun _ => 26) (fun _ => 2))
      (splitAt 893016639 (fun _ => 0) (splitAt 893291079 (fun _ => 42) (fun _ => 20)))))
    (splitAt 907044849
     (splitAt 899092994
      (splitAt 898146288 (fun _ => 24) (fun _ => 0))
      (splitAt 900309683 (fun _ => 26) (splitAt 900871269 (fun _ => 14) (fun _ => 44))))
     (splitAt 912571139
      (splitAt 908404718 (fun _ => 20) (splitAt 910036773 (fun _ => 12) (fun _ => 18)))
      (splitAt 914220923 (fun _ => 2) (splitAt 914314364 (fun _ => 22) (fun _ => 8)))))))
def section914399274 : ℕ → ℕ :=
  (splitAt 942040013
   (splitAt 931287044
    (splitAt 923494919
     (splitAt 914590569
      (splitAt 914587308 (fun _ => 2) (fun _ => 0))
      (splitAt 918926918 (fun _ => 48) (splitAt 921328494 (fun _ => 40) (fun _ => 32))))
     (splitAt 928267958
      (splitAt 927936503 (fun _ => 2) (fun _ => 40))
      (splitAt 930138528 (fun _ => 44) (splitAt 930147909 (fun _ => 0) (fun _ => 34)))))
    (splitAt 937214429
     (splitAt 936069783
      (splitAt 931764869 (fun _ => 2) (fun _ => 14))
      (splitAt 936174689 (fun _ => 12) (splitAt 936214253 (fun _ => 10) (fun _ => 28))))
     (splitAt 938278878
      (splitAt 937455869 (fun _ => 9) (fun _ => 36))
      (splitAt 939711309 (fun _ => 30) (splitAt 940616369 (fun _ => 18) (fun _ => 42))))))
   (splitAt 955625678
    (splitAt 947344283
     (splitAt 946601504
      (splitAt 942312074 (fun _ => 0) (fun _ => 2))
      (splitAt 946724093 (fun _ => 28) (splitAt 946848674 (fun _ => 16) (fun _ => 7))))
     (splitAt 949323393
      (splitAt 948907323 (fun _ => 4) (fun _ => 0))
      (splitAt 950636859 (fun _ => 2) (splitAt 955063403 (fun _ => 14) (fun _ => 40)))))
    (splitAt 961220619
     (splitAt 958914644
      (splitAt 956604579 (fun _ => 22) (fun _ => 0))
      (splitAt 959175074 (fun _ => 22) (splitAt 961200258 (fun _ => 42) (fun _ => 12))))
     (splitAt 964093499
      (splitAt 962878994 (fun _ => 14) (splitAt 963130959 (fun _ => 16) (fun _ => 32)))
      (splitAt 964610994 (fun _ => 18) (splitAt 964656263 (fun _ => 2) (fun _ => 0)))))))
def section965536304 : ℕ → ℕ :=
  (splitAt 990794894
   (splitAt 979770033
    (splitAt 967449084
     (splitAt 966332378
      (splitAt 966112214 (fun _ => 2) (fun _ => 10))
      (splitAt 967101933 (fun _ => 46) (splitAt 967161743 (fun _ => 0) (fun _ => 36))))
     (splitAt 973447703
      (splitAt 967554684 (fun _ => 22) (fun _ => 44))
      (splitAt 973728513 (fun _ => 0) (splitAt 978737949 (fun _ => 32) (fun _ => 2)))))
    (splitAt 984580058
     (splitAt 982057578
      (splitAt 980056089 (fun _ => 18) (fun _ => 12))
      (splitAt 982455684 (fun _ => 0) (splitAt 983156874 (fun _ => 40) (fun _ => 30))))
     (splitAt 988213809
      (splitAt 984855944 (fun _ => 18) (fun _ => 24))
      (splitAt 988479098 (fun _ => 30) (splitAt 990565398 (fun _ => 12) (fun _ => 40))))))
   (splitAt 1006032018
    (splitAt 1001374134
     (splitAt 993209109
      (splitAt 992415569 (fun _ => 16) (fun _ => 2))
      (splitAt 996228233 (fun _ => 38) (splitAt 998907329 (fun _ => 0) (fun _ => 46))))
     (splitAt 1003703703
      (splitAt 1003544274 (fun _ => 24) (fun _ => 0))
      (splitAt 1004612994 (fun _ => 24) (splitAt 1005046424 (fun _ => 30) (fun _ => 24)))))
    (splitAt 1014516668
     (splitAt 1009674764
      (splitAt 1007465349 (fun _ => 36) (fun _ => 0))
      (splitAt 1011208629 (fun _ => 28) (splitAt 1011769329 (fun _ => 24) (fun _ => 0))))
     (splitAt 1018428618
      (splitAt 1015396709 (fun _ => 9) (splitAt 1016460473 (fun _ => 12) (fun _ => 2)))
      (splitAt 1018775588 (fun _ => 26) (splitAt 1024015559 (fun _ => 2) (fun _ => 8)))))))
def section1027195593 : ℕ → ℕ :=
  (splitAt 1054487103
   (splitAt 1042702838
    (splitAt 1031337368
     (splitAt 1028352024
      (splitAt 1027347683 (fun _ => 2) (fun _ => 18))
      (splitAt 1028705234 (fun _ => 26) (splitAt 1030859594 (fun _ => 14) (fun _ => 24))))
     (splitAt 1033105808
      (splitAt 1032166599 (fun _ => 12) (fun _ => 16))
      (splitAt 1034770644 (fun _ => 18) (splitAt 1037521679 (fun _ => 0) (fun _ => 2)))))
    (splitAt 1047738174
     (splitAt 1045121063
      (splitAt 1044418559 (fun _ => 18) (fun _ => 16))
      (splitAt 1045239939 (fun _ => 7) (splitAt 1045529219 (fun _ => 12) (fun _ => 42))))
     (splitAt 1051538523
      (splitAt 1048200083 (fun _ => 34) (fun _ => 4))
      (splitAt 1052758499 (fun _ => 14) (splitAt 1054034298 (fun _ => 30) (fun _ => 36))))))
   (splitAt 1062140529
    (splitAt 1058273823
     (splitAt 1056807659
      (splitAt 1055077788 (fun _ => 20) (fun _ => 32))
      (splitAt 1057316654 (fun _ => 0) (splitAt 1057331559 (fun _ => 40) (fun _ => 34))))
     (splitAt 1058465289
      (splitAt 1058355069 (fun _ => 36) (fun _ => 18))
      (splitAt 1059917133 (fun _ => 34) (splitAt 1060285364 (fun _ => 38) (fun _ => 42)))))
    (splitAt 1068640979
     (splitAt 1063799039
      (splitAt 1062737258 (fun _ => 20) (fun _ => 42))
      (splitAt 1065655799 (fun _ => 18) (splitAt 1065672519 (fun _ => 36) (fun _ => 6))))
     (splitAt 1072462389
      (splitAt 1071287679 (fun _ => 4) (splitAt 1072112808 (fun _ => 36) (fun _ => 2)))
      (splitAt 1077060114 (fun _ => 16) (splitAt 1077271883 (fun _ => 0) (fun _ => 40)))))))
def section1078049114 : ℕ → ℕ :=
  (splitAt 1099573713
   (splitAt 1087842228
    (splitAt 1082665133
     (splitAt 1079188469
      (splitAt 1078667823 (fun _ => 2) (fun _ => 26))
      (splitAt 1080069473 (fun _ => 2) (splitAt 1080262643 (fun _ => 14) (fun _ => 46))))
     (splitAt 1084930518
      (splitAt 1084382499 (fun _ => 18) (fun _ => 2))
      (splitAt 1084947078 (fun _ => 44) (splitAt 1087607133 (fun _ => 36) (fun _ => 2)))))
    (splitAt 1090613228
     (splitAt 1089688733
      (splitAt 1088474294 (fun _ => 42) (fun _ => 0))
      (splitAt 1089876998 (fun _ => 2) (splitAt 1090105289 (fun _ => 26) (fun _ => 42))))
     (splitAt 1092210378
      (splitAt 1091267273 (fun _ => 34) (fun _ => 46))
      (splitAt 1094679978 (fun _ => 44) (splitAt 1098801624 (fun _ => 0) (fun _ => 16))))))
   (splitAt 1117135268
    (splitAt 1111910114
     (splitAt 1105370109
      (splitAt 1103220974 (fun _ => 0) (fun _ => 16))
      (splitAt 1105801608 (fun _ => 44) (splitAt 1110149864 (fun _ => 2) (fun _ => 40))))
     (splitAt 1113624488
      (splitAt 1112185818 (fun _ => 2) (fun _ => 20))
      (splitAt 1115154084 (fun _ => 16) (splitAt 1116589593 (fun _ => 0) (fun _ => 14)))))
    (splitAt 1118660013
     (splitAt 1118104349
      (splitAt 1117207004 (fun _ => 36) (fun _ => 32))
      (splitAt 1118211288 (fun _ => 38) (splitAt 1118497478 (fun _ => 14) (fun _ => 36))))
     (splitAt 1122729099
      (splitAt 1120030704 (fun _ => 0) (splitAt 1122056178 (fun _ => 11) (fun _ => 24)))
      (splitAt 1123175499 (fun _ => 14) (splitAt 1123444803 (fun _ => 46) (fun _ => 48)))))))
def section1124387019 : ℕ → ℕ :=
  (splitAt 1144309383
   (splitAt 1133703183
    (splitAt 1127897208
     (splitAt 1126937378
      (splitAt 1124716623 (fun _ => 42) (fun _ => 20))
      (splitAt 1126992108 (fun _ => 26) (splitAt 1127236128 (fun _ => 36) (fun _ => 18))))
     (splitAt 1129239354
      (splitAt 1128115259 (fun _ => 40) (fun _ => 12))
      (splitAt 1129743269 (fun _ => 2) (splitAt 1132935123 (fun _ => 14) (fun _ => 10)))))
    (splitAt 1139529083
     (splitAt 1135724798
      (splitAt 1135024419 (fun _ => 8) (fun _ => 20))
      (splitAt 1136370324 (fun _ => 2) (splitAt 1139243954 (fun _ => 48) (fun _ => 36))))
     (splitAt 1143331443
      (splitAt 1139747894 (fun _ => 14) (fun _ => 2))
      (splitAt 1143584433 (fun _ => 18) (splitAt 1144069728 (fun _ => 44) (fun _ => 12))))))
   (splitAt 1162681893
    (splitAt 1157036678
     (splitAt 1146083859
      (splitAt 1145466828 (fun _ => 30) (fun _ => 36))
      (splitAt 1148254889 (fun _ => 24) (splitAt 1149425484 (fun _ => 34) (fun _ => 0))))
     (splitAt 1160440839
      (splitAt 1159218869 (fun _ => 18) (fun _ => 24))
      (splitAt 1161345239 (fun _ => 16) (splitAt 1162026983 (fun _ => 20) (fun _ => 48)))))
    (splitAt 1169187009
     (splitAt 1163365644
      (splitAt 1163165103 (fun _ => 12) (fun _ => 22))
      (splitAt 1166089113 (fun _ => 14) (splitAt 1167364118 (fun _ => 0) (fun _ => 46))))
     (splitAt 1173574679
      (splitAt 1170186969 (fun _ => 2) (splitAt 1172764929 (fun _ => 0) (fun _ => 28)))
      (splitAt 1174335348 (fun _ => 2) (splitAt 1176230678 (fun _ => 46) (fun _ => 34)))))))
def section1176731829 : ℕ → ℕ :=
  (splitAt 1204287009
   (splitAt 1195952678
    (splitAt 1183387664
     (splitAt 1178446479
      (splitAt 1177651239 (fun _ => 0) (fun _ => 2))
      (splitAt 1178582633 (fun _ => 34) (splitAt 1180463468 (fun _ => 2) (fun _ => 14))))
     (splitAt 1186928579
      (splitAt 1183593968 (fun _ => 16) (fun _ => 12))
      (splitAt 1187302683 (fun _ => 40) (splitAt 1191557523 (fun _ => 9) (fun _ => 18)))))
    (splitAt 1199132328
     (splitAt 1197682449
      (splitAt 1197107238 (fun _ => 20) (fun _ => 0))
      (splitAt 1198031153 (fun _ => 28) (splitAt 1198983963 (fun _ => 14) (fun _ => 20))))
     (splitAt 1200164613
      (splitAt 1199140448 (fun _ => 2) (splitAt 1199783078 (fun _ => 0) (fun _ => 14)))
      (splitAt 1202576018 (fun _ => 2) (splitAt 1203959318 (fun _ => 44) (fun _ => 18))))))
   (splitAt 1227876993
    (splitAt 1209395889
     (splitAt 1206791838
      (splitAt 1205863979 (fun _ => 2) (fun _ => 16))
      (splitAt 1206980114 (fun _ => 24) (splitAt 1208428583 (fun _ => 2) (fun _ => 14))))
     (splitAt 1216759413
      (splitAt 1216689513 (fun _ => 28) (fun _ => 12))
      (splitAt 1220714754 (fun _ => 24) (splitAt 1223396099 (fun _ => 0) (fun _ => 32)))))
    (splitAt 1232769878
     (splitAt 1230178763
      (splitAt 1228501524 (fun _ => 26) (fun _ => 2))
      (splitAt 1231051868 (fun _ => 28) (splitAt 1231474724 (fun _ => 2) (fun _ => 28))))
     (splitAt 1235811413
      (splitAt 1233224949 (fun _ => 34) (splitAt 1234294233 (fun _ => 0) (fun _ => 20)))
      (splitAt 1236291464 (fun _ => 42) (splitAt 1236293079 (fun _ => 24) (fun _ => 12)))))))
def section1236970968 : ℕ → ℕ :=
  (splitAt 1260579878
   (splitAt 1252299839
    (splitAt 1244049924
     (splitAt 1239291963
      (splitAt 1239048423 (fun _ => 11) (fun _ => 36))
      (splitAt 1239644049 (fun _ => 26) (splitAt 1243041713 (fun _ => 36) (fun _ => 16))))
     (splitAt 1250765198
      (splitAt 1249078983 (fun _ => 2) (fun _ => 26))
      (splitAt 1252053138 (fun _ => 20) (splitAt 1252135974 (fun _ => 26) (fun _ => 36)))))
    (splitAt 1255541903
     (splitAt 1254063993
      (splitAt 1253786238 (fun _ => 22) (fun _ => 18))
      (splitAt 1254365903 (fun _ => 0) (splitAt 1255518513 (fun _ => 12) (fun _ => 26))))
     (splitAt 1259000178
      (splitAt 1258321934 (fun _ => 40) (fun _ => 14))
      (splitAt 1260420324 (fun _ => 0) (splitAt 1260564179 (fun _ => 20) (fun _ => 30))))))
   (splitAt 1274707623
    (splitAt 1268835113
     (splitAt 1265575374
      (splitAt 1262898714 (fun _ => 12) (fun _ => 8))
      (splitAt 1266814383 (fun _ => 22) (splitAt 1268553473 (fun _ => 40) (fun _ => 18))))
     (splitAt 1269446948
      (splitAt 1269193244 (fun _ => 40) (fun _ => 2))
      (splitAt 1271465823 (fun _ => 20) (splitAt 1273351958 (fun _ => 2) (fun _ => 16)))))
    (splitAt 1279761998
     (splitAt 1277529264
      (splitAt 1274844153 (fun _ => 34) (fun _ => 2))
      (splitAt 1277961893 (fun _ => 24) (splitAt 1278945278 (fun _ => 2) (fun _ => 22))))
     (splitAt 1281036374
      (splitAt 1280227013 (fun _ => 0) (splitAt 1280583294 (fun _ => 16) (fun _ => 24)))
      (splitAt 1282159869 (fun _ => 8) (splitAt 1283253123 (fun _ => 38) (fun _ => 42)))))))
def section1288117619 : ℕ → ℕ :=
  (splitAt 1315604969
   (splitAt 1294055684
    (splitAt 1290889509
     (splitAt 1289336508
      (splitAt 1288178693 (fun _ => 26) (fun _ => 2))
      (splitAt 1289889389 (fun _ => 5) (splitAt 1290319163 (fun _ => 10) (fun _ => 20))))
     (splitAt 1291323959
      (splitAt 1291172463 (fun _ => 26) (fun _ => 46))
      (splitAt 1292529849 (fun _ => 2) (splitAt 1293854088 (fun _ => 14) (fun _ => 12)))))
    (splitAt 1307286113
     (splitAt 1302987408
      (splitAt 1295949723 (fun _ => 5) (fun _ => 0))
      (splitAt 1303067294 (fun _ => 7) (splitAt 1307270384 (fun _ => 28) (fun _ => 6))))
     (splitAt 1313554923
      (splitAt 1311983594 (fun _ => 22) (fun _ => 0))
      (splitAt 1314141864 (fun _ => 20) (splitAt 1314462963 (fun _ => 36) (fun _ => 0))))))
   (splitAt 1327239659
    (splitAt 1318704209
     (splitAt 1317008354
      (splitAt 1316888018 (fun _ => 14) (fun _ => 2))
      (splitAt 1317202404 (fun _ => 46) (splitAt 1318256048 (fun _ => 14) (fun _ => 2))))
     (splitAt 1319740214
      (splitAt 1319678339 (fun _ => 38) (fun _ => 11))
      (splitAt 1323698453 (fun _ => 34) (splitAt 1326164478 (fun _ => 16) (fun _ => 30)))))
    (splitAt 1330810623
     (splitAt 1329472524
      (splitAt 1327579853 (fun _ => 2) (fun _ => 28))
      (splitAt 1330249533 (fun _ => 2) (splitAt 1330482174 (fun _ => 16) (fun _ => 2))))
     (splitAt 1334381069
      (splitAt 1330921769 (fun _ => 34) (splitAt 1334152344 (fun _ => 46) (fun _ => 0)))
      (splitAt 1335641969 (fun _ => 40) (splitAt 1335848183 (fun _ => 2) (fun _ => 26)))))))
def section1336076534 : ℕ → ℕ :=
  (splitAt 1368324239
   (splitAt 1352443829
    (splitAt 1344682493
     (splitAt 1338460869
      (splitAt 1336855784 (fun _ => 2) (fun _ => 12))
      (splitAt 1340347388 (fun _ => 4) (splitAt 1343795978 (fun _ => 8) (fun _ => 0))))
     (splitAt 1346106323
      (splitAt 1345345803 (fun _ => 40) (fun _ => 14))
      (splitAt 1347696569 (fun _ => 26) (splitAt 1351519848 (fun _ => 2) (fun _ => 12)))))
    (splitAt 1362746523
     (splitAt 1359059954
      (splitAt 1356778509 (fun _ => 0) (fun _ => 2))
      (splitAt 1359837474 (fun _ => 0) (splitAt 1360471208 (fun _ => 34) (fun _ => 2))))
     (splitAt 1364996094
      (splitAt 1364053878 (fun _ => 42) (fun _ => 16))
      (splitAt 1366054734 (fun _ => 18) (splitAt 1367212119 (fun _ => 2) (fun _ => 38))))))
   (splitAt 1375781988
    (splitAt 1372253024
     (splitAt 1370186298
      (splitAt 1369291733 (fun _ => 18) (fun _ => 2))
      (splitAt 1370560224 (fun _ => 36) (splitAt 1370579348 (fun _ => 38) (fun _ => 20))))
     (splitAt 1373278214
      (splitAt 1372859168 (fun _ => 42) (fun _ => 2))
      (splitAt 1373325333 (fun _ => 36) (splitAt 1373780958 (fun _ => 2) (fun _ => 18)))))
    (splitAt 1380942294
     (splitAt 1376681549
      (splitAt 1376219973 (fun _ => 38) (fun _ => 34))
      (splitAt 1376714988 (fun _ => 40) (splitAt 1377058044 (fun _ => 48) (fun _ => 0))))
     (splitAt 1384871759
      (splitAt 1381461333 (fun _ => 22) (splitAt 1384075704 (fun _ => 11) (fun _ => 10)))
      (splitAt 1385978844 (fun _ => 18) (splitAt 1386750734 (fun _ => 14) (fun _ => 0)))))))
def section1387193738 : ℕ → ℕ :=
  (splitAt 1408387239
   (splitAt 1398608939
    (splitAt 1391824443
     (splitAt 1388214434
      (splitAt 1387411599 (fun _ => 2) (fun _ => 14))
      (splitAt 1389786389 (fun _ => 0) (splitAt 1390983909 (fun _ => 14) (fun _ => 0))))
     (splitAt 1393238439
      (splitAt 1392161229 (fun _ => 2) (fun _ => 28))
      (splitAt 1393445898 (fun _ => 36) (splitAt 1395694724 (fun _ => 0) (fun _ => 32)))))
    (splitAt 1404305648
     (splitAt 1399573914
      (splitAt 1398836898 (fun _ => 2) (fun _ => 12))
      (splitAt 1403671518 (fun _ => 20) (splitAt 1404043559 (fun _ => 0) (fun _ => 18))))
     (splitAt 1407349424
      (splitAt 1405353759 (fun _ => 46) (splitAt 1407039123 (fun _ => 34) (fun _ => 2)))
      (splitAt 1407867249 (fun _ => 38) (splitAt 1407987879 (fun _ => 18) (fun _ => 40))))))
   (splitAt 1421328743
    (splitAt 1415986119
     (splitAt 1411994439
      (splitAt 1410701079 (fun _ => 0) (fun _ => 30))
      (splitAt 1412445024 (fun _ => 0) (splitAt 1414590923 (fun _ => 2) (fun _ => 18))))
     (splitAt 1418544348
      (splitAt 1417278573 (fun _ => 24) (fun _ => 2))
      (splitAt 1419116958 (fun _ => 18) (splitAt 1421194353 (fun _ => 22) (fun _ => 38)))))
    (splitAt 1428515534
     (splitAt 1422941748
      (splitAt 1421746233 (fun _ => 14) (fun _ => 18))
      (splitAt 1423886844 (fun _ => 22) (splitAt 1427151413 (fun _ => 2) (fun _ => 0))))
     (splitAt 1431994163
      (splitAt 1429064184 (fun _ => 8) (splitAt 1431766509 (fun _ => 0) (fun _ => 42)))
      (splitAt 1432582809 (fun _ => 2) (splitAt 1434114563 (fun _ => 42) (fun _ => 2)))))))
def section1434632474 : ℕ → ℕ :=
  (splitAt 1454206523
   (splitAt 1439952978
    (splitAt 1437388818
     (splitAt 1436083749
      (splitAt 1435210884 (fun _ => 20) (fun _ => 18))
      (splitAt 1436271438 (fun _ => 40) (splitAt 1436834628 (fun _ => 34) (fun _ => 0))))
     (splitAt 1437539894
      (splitAt 1437398324 (fun _ => 40) (fun _ => 28))
      (splitAt 1439290563 (fun _ => 16) (splitAt 1439833199 (fun _ => 44) (fun _ => 24)))))
    (splitAt 1445697638
     (splitAt 1441382373
      (splitAt 1440600998 (fun _ => 34) (fun _ => 14))
      (splitAt 1444157724 (fun _ => 40) (splitAt 1444343913 (fun _ => 18) (fun _ => 40))))
     (splitAt 1447862973
      (splitAt 1446549143 (fun _ => 14) (fun _ => 20))
      (splitAt 1448238684 (fun _ => 28) (splitAt 1450483584 (fun _ => 2) (fun _ => 24))))))
   (splitAt 1468767939
    (splitAt 1464307623
     (splitAt 1459197548
      (splitAt 1454532879 (fun _ => 34) (fun _ => 42))
      (splitAt 1459218443 (fun _ => 20) (splitAt 1461073868 (fun _ => 36) (fun _ => 0))))
     (splitAt 1464689828
      (splitAt 1464493784 (fun _ => 32) (fun _ => 2))
      (splitAt 1465502388 (fun _ => 0) (splitAt 1466870603 (fun _ => 44) (fun _ => 40)))))
    (splitAt 1470951879
     (splitAt 1469460638
      (splitAt 1468978704 (fun _ => 24) (fun _ => 34))
      (splitAt 1470088373 (fun _ => 48) (splitAt 1470809258 (fun _ => 2) (fun _ => 22))))
     (splitAt 1474396053
      (splitAt 1472325974 (fun _ => 0) (splitAt 1472973773 (fun _ => 36) (fun _ => 26)))
      (splitAt 1475190449 (fun _ => 30) (splitAt 1478795208 (fun _ => 28) (fun _ => 0)))))))
def section1479714278 : ℕ → ℕ :=
  (splitAt 1494414054
   (splitAt 1487732358
    (splitAt 1484153738
     (splitAt 1480207278
      (splitAt 1479981923 (fun _ => 12) (fun _ => 14))
      (splitAt 1480276569 (fun _ => 42) (splitAt 1481940203 (fun _ => 30) (fun _ => 0))))
     (splitAt 1486629564
      (splitAt 1486348089 (fun _ => 8) (fun _ => 2))
      (splitAt 1487041038 (fun _ => 20) (splitAt 1487542184 (fun _ => 34) (fun _ => 22)))))
    (splitAt 1491503043
     (splitAt 1489212734
      (splitAt 1487894573 (fun _ => 26) (fun _ => 18))
      (splitAt 1490222414 (fun _ => 20) (splitAt 1490737728 (fun _ => 38) (fun _ => 18))))
     (splitAt 1492203549
      (splitAt 1491743594 (fun _ => 0) (fun _ => 44))
      (splitAt 1493724449 (fun _ => 32) (splitAt 1494394724 (fun _ => 38) (fun _ => 14))))))
   (splitAt 1507533279
    (splitAt 1499461544
     (splitAt 1495705323
      (splitAt 1495222269 (fun _ => 34) (fun _ => 20))
      (splitAt 1496756424 (fun _ => 18) (splitAt 1499372259 (fun _ => 38) (fun _ => 16))))
     (splitAt 1501173494
      (splitAt 1499485754 (fun _ => 44) (fun _ => 2))
      (splitAt 1501760834 (fun _ => 16) (splitAt 1506481403 (fun _ => 0) (fun _ => 4)))))
    (splitAt 1513584534
     (splitAt 1507776828
      (splitAt 1507538373 (fun _ => 40) (fun _ => 46))
      (splitAt 1509542459 (fun _ => 0) (splitAt 1510858344 (fun _ => 14) (fun _ => 2))))
     (splitAt 1516038468
      (splitAt 1514590964 (fun _ => 20) (splitAt 1515229539 (fun _ => 0) (fun _ => 2)))
      (splitAt 1517095514 (fun _ => 36) (splitAt 1517961314 (fun _ => 12) (fun _ => 20)))))))
def section1521114914 : ℕ → ℕ :=
  (splitAt 1547222628
   (splitAt 1533565679
    (splitAt 1524548279
     (splitAt 1522413839
      (splitAt 1521652713 (fun _ => 24) (fun _ => 2))
      (splitAt 1523007813 (fun _ => 42) (splitAt 1524070863 (fun _ => 14) (fun _ => 18))))
     (splitAt 1529957639
      (splitAt 1526738784 (fun _ => 22) (fun _ => 40))
      (splitAt 1530542613 (fun _ => 12) (splitAt 1530564924 (fun _ => 0) (fun _ => 38)))))
    (splitAt 1539490379
     (splitAt 1534353618
      (splitAt 1533813279 (fun _ => 48) (fun _ => 40))
      (splitAt 1535218538 (fun _ => 44) (splitAt 1537944168 (fun _ => 2) (fun _ => 42))))
     (splitAt 1542659634
      (splitAt 1541528534 (fun _ => 24) (fun _ => 0))
      (splitAt 1543659663 (fun _ => 46) (splitAt 1544296499 (fun _ => 34) (fun _ => 2))))))
   (splitAt 1559257854
    (splitAt 1555342709
     (splitAt 1549053188
      (splitAt 1547329674 (fun _ => 0) (fun _ => 44))
      (splitAt 1551834174 (fun _ => 0) (splitAt 1554606599 (fun _ => 40) (fun _ => 38))))
     (splitAt 1557033039
      (splitAt 1556632163 (fun _ => 0) (fun _ => 40))
      (splitAt 1558716189 (fun _ => 0) (splitAt 1558751684 (fun _ => 24) (fun _ => 46)))))
    (splitAt 1568304383
     (splitAt 1562127894
      (splitAt 1562084948 (fun _ => 12) (fun _ => 20))
      (splitAt 1562278968 (fun _ => 32) (splitAt 1566036908 (fun _ => 20) (fun _ => 16))))
     (splitAt 1570835378
      (splitAt 1570041888 (fun _ => 12) (splitAt 1570598304 (fun _ => 32) (fun _ => 14)))
      (splitAt 1571178243 (fun _ => 18) (splitAt 1577135373 (fun _ => 42) (fun _ => 0)))))))
def section1578971433 : ℕ → ℕ :=
  (splitAt 1607202749
   (splitAt 1589164673
    (splitAt 1582280523
     (splitAt 1580097059
      (splitAt 1579380959 (fun _ => 2) (fun _ => 6))
      (splitAt 1580447624 (fun _ => 32) (splitAt 1581392309 (fun _ => 28) (fun _ => 16))))
     (splitAt 1585267553
      (splitAt 1585006773 (fun _ => 2) (fun _ => 12))
      (splitAt 1588272014 (fun _ => 2) (splitAt 1588436313 (fun _ => 12) (fun _ => 16)))))
    (splitAt 1596427949
     (splitAt 1592873433
      (splitAt 1591794479 (fun _ => 2) (fun _ => 36))
      (splitAt 1593350199 (fun _ => 34) (splitAt 1594653104 (fun _ => 46) (fun _ => 16))))
     (splitAt 1600315364
      (splitAt 1597975608 (fun _ => 2) (splitAt 1600173038 (fun _ => 36) (fun _ => 20)))
      (splitAt 1600655823 (fun _ => 38) (splitAt 1603173429 (fun _ => 28) (fun _ => 9))))))
   (splitAt 1620104234
    (splitAt 1616022914
     (splitAt 1610227563
      (splitAt 1610054514 (fun _ => 14) (fun _ => 40))
      (splitAt 1612143078 (fun _ => 9) (splitAt 1614742929 (fun _ => 24) (fun _ => 18))))
     (splitAt 1617974568
      (splitAt 1617714033 (fun _ => 34) (fun _ => 36))
      (splitAt 1618288844 (fun _ => 0) (splitAt 1618431278 (fun _ => 6) (fun _ => 18)))))
    (splitAt 1627037183
     (splitAt 1622782653
      (splitAt 1621921604 (fun _ => 14) (fun _ => 2))
      (splitAt 1625049918 (fun _ => 0) (splitAt 1626463874 (fun _ => 2) (fun _ => 18))))
     (splitAt 1630729289
      (splitAt 1627276263 (fun _ => 32) (splitAt 1628552933 (fun _ => 24) (fun _ => 14)))
      (splitAt 1630755849 (fun _ => 2) (splitAt 1633777098 (fun _ => 24) (fun _ => 34)))))))
def section1634222508 : ℕ → ℕ :=
  (splitAt 1651940754
   (splitAt 1641324603
    (splitAt 1636819613
     (splitAt 1635882848
      (splitAt 1634920278 (fun _ => 2) (fun _ => 14))
      (splitAt 1636023069 (fun _ => 36) (splitAt 1636285803 (fun _ => 12) (fun _ => 18))))
     (splitAt 1639648974
      (splitAt 1638574938 (fun _ => 42) (fun _ => 16))
      (splitAt 1640387858 (fun _ => 4) (splitAt 1640852213 (fun _ => 12) (fun _ => 22)))))
    (splitAt 1647453024
     (splitAt 1642948578
      (splitAt 1642014108 (fun _ => 12) (fun _ => 18))
      (splitAt 1643273784 (fun _ => 48) (splitAt 1647049268 (fun _ => 18) (fun _ => 40))))
     (splitAt 1648396904
      (splitAt 1648113023 (fun _ => 0) (fun _ => 14))
      (splitAt 1651269674 (fun _ => 12) (splitAt 1651597253 (fun _ => 2) (fun _ => 16))))))
   (splitAt 1668721439
    (splitAt 1661837658
     (splitAt 1655228783
      (splitAt 1655146323 (fun _ => 26) (fun _ => 14))
      (splitAt 1656307518 (fun _ => 22) (splitAt 1659555623 (fun _ => 11) (fun _ => 20))))
     (splitAt 1664592734
      (splitAt 1664290583 (fun _ => 0) (fun _ => 36))
      (splitAt 1664841603 (fun _ => 20) (splitAt 1668168959 (fun _ => 22) (fun _ => 0)))))
    (splitAt 1677002009
     (splitAt 1672445003
      (splitAt 1668951774 (fun _ => 34) (fun _ => 32))
      (splitAt 1675942049 (fun _ => 42) (splitAt 1676364608 (fun _ => 22) (fun _ => 0))))
     (splitAt 1680061964
      (splitAt 1677455694 (fun _ => 26) (splitAt 1677682379 (fun _ => 16) (fun _ => 38)))
      (splitAt 1681134648 (fun _ => 20) (splitAt 1681272518 (fun _ => 2) (fun _ => 12)))))))
def section1682519543 : ℕ → ℕ :=
  (splitAt 1712320353
   (splitAt 1697866664
    (splitAt 1694752068
     (splitAt 1689433319
      (splitAt 1688272289 (fun _ => 0) (fun _ => 2))
      (splitAt 1691210703 (fun _ => 16) (splitAt 1693760873 (fun _ => 0) (fun _ => 10))))
     (splitAt 1695078779
      (splitAt 1694924448 (fun _ => 6) (fun _ => 38))
      (splitAt 1695097413 (fun _ => 36) (splitAt 1697682723 (fun _ => 30) (fun _ => 42)))))
    (splitAt 1708218909
     (splitAt 1706758814
      (splitAt 1705791204 (fun _ => 22) (fun _ => 42))
      (splitAt 1707097634 (fun _ => 44) (splitAt 1707457574 (fun _ => 38) (fun _ => 20))))
     (splitAt 1710365634
      (splitAt 1709506524 (fun _ => 18) (fun _ => 2))
      (splitAt 1710471809 (fun _ => 42) (splitAt 1710971439 (fun _ => 44) (fun _ => 34))))))
   (splitAt 1720213143
    (splitAt 1717113624
     (splitAt 1716292599
      (splitAt 1714461509 (fun _ => 2) (fun _ => 12))
      (splitAt 1716368204 (fun _ => 0) (splitAt 1716894389 (fun _ => 40) (fun _ => 36))))
     (splitAt 1718145909
      (splitAt 1717397369 (fun _ => 44) (fun _ => 16))
      (splitAt 1719009719 (fun _ => 38) (splitAt 1719984474 (fun _ => 2) (fun _ => 44)))))
    (splitAt 1724133968
     (splitAt 1721619029
      (splitAt 1721617118 (fun _ => 38) (fun _ => 34))
      (splitAt 1722696029 (fun _ => 12) (splitAt 1724116158 (fun _ => 24) (fun _ => 46))))
     (splitAt 1726629884
      (splitAt 1725189429 (fun _ => 4) (splitAt 1725530433 (fun _ => 0) (fun _ => 38)))
      (splitAt 1726782983 (fun _ => 0) (splitAt 1727134199 (fun _ => 9) (fun _ => 14)))))))
def section1727204399 : ℕ → ℕ :=
  (splitAt 1749221903
   (splitAt 1741774904
    (splitAt 1735805964
     (splitAt 1730608229
      (splitAt 1729341198 (fun _ => 40) (fun _ => 14))
      (splitAt 1731749219 (fun _ => 30) (splitAt 1734699393 (fun _ => 18) (fun _ => 16))))
     (splitAt 1739381529
      (splitAt 1738840653 (fun _ => 2) (fun _ => 12))
      (splitAt 1741050498 (fun _ => 24) (splitAt 1741148829 (fun _ => 2) (fun _ => 14)))))
    (splitAt 1745414193
     (splitAt 1742097663
      (splitAt 1741803669 (fun _ => 44) (fun _ => 18))
      (splitAt 1742910054 (fun _ => 38) (splitAt 1743885824 (fun _ => 0) (fun _ => 46))))
     (splitAt 1746411588
      (splitAt 1745603888 (fun _ => 40) (fun _ => 46))
      (splitAt 1747334243 (fun _ => 24) (splitAt 1748672063 (fun _ => 16) (fun _ => 32))))))
   (splitAt 1754845134
    (splitAt 1753922069
     (splitAt 1752198768
      (splitAt 1749902868 (fun _ => 2) (fun _ => 26))
      (splitAt 1752572558 (fun _ => 22) (splitAt 1753452813 (fun _ => 2) (fun _ => 32))))
     (splitAt 1754653698
      (splitAt 1754223119 (fun _ => 42) (fun _ => 32))
      (splitAt 1754674028 (fun _ => 48) (splitAt 1754771918 (fun _ => 0) (fun _ => 38)))))
    (splitAt 1758319019
     (splitAt 1756838729
      (splitAt 1755794058 (fun _ => 16) (fun _ => 2))
      (splitAt 1757890173 (fun _ => 34) (splitAt 1758227499 (fun _ => 18) (fun _ => 46))))
     (splitAt 1759971204
      (splitAt 1758600443 (fun _ => 0) (splitAt 1759614008 (fun _ => 28) (fun _ => 12)))
      (splitAt 1767023169 (fun _ => 22) (splitAt 1769518989 (fun _ => 20) (fun _ => 0)))))))
def section1771728968 : ℕ → ℕ :=
  (splitAt 1788315113
   (splitAt 1779592239
    (splitAt 1777122489
     (splitAt 1773627678
      (splitAt 1772248919 (fun _ => 32) (fun _ => 40))
      (splitAt 1775431368 (fun _ => 16) (splitAt 1776736434 (fun _ => 0) (fun _ => 14))))
     (splitAt 1778629953
      (splitAt 1778487174 (fun _ => 0) (fun _ => 22))
      (splitAt 1778674289 (fun _ => 12) (splitAt 1779350003 (fun _ => 30) (fun _ => 32)))))
    (splitAt 1785966639
     (splitAt 1780910073
      (splitAt 1779915083 (fun _ => 34) (fun _ => 14))
      (splitAt 1784143613 (fun _ => 34) (splitAt 1785817649 (fun _ => 0) (fun _ => 26))))
     (splitAt 1786213254
      (splitAt 1786178763 (fun _ => 2) (fun _ => 0))
      (splitAt 1786304849 (fun _ => 26) (splitAt 1786354994 (fun _ => 18) (fun _ => 20))))))
   (splitAt 1802157023
    (splitAt 1795915284
     (splitAt 1790168643
      (splitAt 1788324153 (fun _ => 16) (fun _ => 30))
      (splitAt 1791682044 (fun _ => 18) (splitAt 1792017834 (fun _ => 46) (fun _ => 12))))
     (splitAt 1798243328
      (splitAt 1797871539 (fun _ => 34) (fun _ => 16))
      (splitAt 1800880314 (fun _ => 0) (splitAt 1801028073 (fun _ => 7) (fun _ => 46)))))
    (splitAt 1809995304
     (splitAt 1805326443
      (splitAt 1804615239 (fun _ => 22) (fun _ => 32))
      (splitAt 1808010138 (fun _ => 44) (splitAt 1808144294 (fun _ => 2) (fun _ => 24))))
     (splitAt 1818424134
      (splitAt 1810097079 (fun _ => 44) (splitAt 1815293249 (fun _ => 28) (fun _ => 2)))
      (splitAt 1820416259 (fun _ => 22) (splitAt 1823699414 (fun _ => 42) (fun _ => 36)))))))
def section1824483603 : ℕ → ℕ :=
  (splitAt 1841175144
   (splitAt 1831547583
    (splitAt 1828976048
     (splitAt 1825278984
      (splitAt 1824493998 (fun _ => 26) (fun _ => 12))
      (splitAt 1825623954 (fun _ => 7) (splitAt 1826649083 (fun _ => 44) (fun _ => 0))))
     (splitAt 1829470344
      (splitAt 1829402148 (fun _ => 38) (fun _ => 0))
      (splitAt 1830180233 (fun _ => 4) (splitAt 1830424608 (fun _ => 28) (fun _ => 12)))))
    (splitAt 1836029564
     (splitAt 1832355588
      (splitAt 1832024658 (fun _ => 46) (fun _ => 32))
      (splitAt 1833300789 (fun _ => 20) (splitAt 1835237348 (fun _ => 2) (fun _ => 36))))
     (splitAt 1838547053
      (splitAt 1837491509 (fun _ => 46) (fun _ => 2))
      (splitAt 1839013083 (fun _ => 38) (splitAt 1840548644 (fun _ => 22) (fun _ => 42))))))
   (splitAt 1849204578
    (splitAt 1843773323
     (splitAt 1841605719
      (splitAt 1841202309 (fun _ => 28) (fun _ => 36))
      (splitAt 1841928788 (fun _ => 26) (splitAt 1842404429 (fun _ => 14) (fun _ => 38))))
     (splitAt 1845630453
      (splitAt 1844267688 (fun _ => 22) (fun _ => 18))
      (splitAt 1845646803 (fun _ => 5) (splitAt 1846099838 (fun _ => 36) (fun _ => 2)))))
    (splitAt 1860621243
     (splitAt 1854726909
      (splitAt 1854152559 (fun _ => 24) (fun _ => 0))
      (splitAt 1855936584 (fun _ => 6) (splitAt 1856321324 (fun _ => 12) (fun _ => 34))))
     (splitAt 1865192679
      (splitAt 1861090823 (fun _ => 24) (splitAt 1864463423 (fun _ => 30) (fun _ => 36)))
      (splitAt 1865212769 (fun _ => 18) (splitAt 1865830944 (fun _ => 26) (fun _ => 42)))))))
def section1866052713 : ℕ → ℕ :=
  (splitAt 1893325004
   (splitAt 1878908159
    (splitAt 1872598319
     (splitAt 1866793509
      (splitAt 1866277928 (fun _ => 16) (fun _ => 40))
      (splitAt 1866973964 (fun _ => 24) (splitAt 1871932808 (fun _ => 32) (fun _ => 0))))
     (splitAt 1877632824
      (splitAt 1876736159 (fun _ => 36) (fun _ => 30))
      (splitAt 1878343808 (fun _ => 2) (splitAt 1878737714 (fun _ => 20) (fun _ => 44)))))
    (splitAt 1889573343
     (splitAt 1887427584
      (splitAt 1881763749 (fun _ => 32) (fun _ => 20))
      (splitAt 1887520388 (fun _ => 10) (splitAt 1887550473 (fun _ => 2) (fun _ => 40))))
     (splitAt 1890544404
      (splitAt 1889902434 (fun _ => 14) (fun _ => 2))
      (splitAt 1890628808 (fun _ => 28) (splitAt 1890886613 (fun _ => 24) (fun _ => 0))))))
   (splitAt 1899161579
    (splitAt 1896468063
     (splitAt 1896179093
      (splitAt 1893802944 (fun _ => 6) (fun _ => 0))
      (splitAt 1896238398 (fun _ => 11) (splitAt 1896280463 (fun _ => 2) (fun _ => 22))))
     (splitAt 1897607303
      (splitAt 1897021919 (fun _ => 18) (fun _ => 20))
      (splitAt 1898887253 (fun _ => 16) (splitAt 1898939424 (fun _ => 44) (fun _ => 42)))))
    (splitAt 1906861523
     (splitAt 1902658958
      (splitAt 1901769933 (fun _ => 40) (fun _ => 38))
      (splitAt 1905476888 (fun _ => 46) (splitAt 1906361004 (fun _ => 42) (fun _ => 38))))
     (splitAt 1910078144
      (splitAt 1908209553 (fun _ => 2) (splitAt 1909141154 (fun _ => 16) (fun _ => 24)))
      (splitAt 1910554874 (fun _ => 38) (splitAt 1910866524 (fun _ => 0) (fun _ => 46)))))))
def section1911097344 : ℕ → ℕ :=
  (splitAt 1940381378
   (splitAt 1924535708
    (splitAt 1917288203
     (splitAt 1916042189
      (splitAt 1912250534 (fun _ => 0) (fun _ => 12))
      (splitAt 1916876754 (fun _ => 32) (splitAt 1916885763 (fun _ => 24) (fun _ => 14))))
     (splitAt 1923127098
      (splitAt 1921692539 (fun _ => 18) (fun _ => 36))
      (splitAt 1923140429 (fun _ => 46) (splitAt 1923598838 (fun _ => 0) (fun _ => 46)))))
    (splitAt 1931635493
     (splitAt 1929304739
      (splitAt 1926858668 (fun _ => 0) (fun _ => 48))
      (splitAt 1930417088 (fun _ => 0) (splitAt 1931230334 (fun _ => 18) (fun _ => 22))))
     (splitAt 1932882518
      (splitAt 1932012458 (fun _ => 28) (fun _ => 22))
      (splitAt 1934994234 (fun _ => 36) (splitAt 1940184978 (fun _ => 10) (fun _ => 24))))))
   (splitAt 1963204733
    (splitAt 1946919128
     (splitAt 1942870664
      (splitAt 1942534403 (fun _ => 46) (fun _ => 20))
      (splitAt 1944007338 (fun _ => 12) (splitAt 1945370819 (fun _ => 22) (fun _ => 0))))
     (splitAt 1948765754
      (splitAt 1947058698 (fun _ => 16) (fun _ => 12))
      (splitAt 1950940058 (fun _ => 44) (splitAt 1957656444 (fun _ => 20) (fun _ => 14)))))
    (splitAt 1969952238
     (splitAt 1969015274
      (splitAt 1967702373 (fun _ => 22) (fun _ => 18))
      (splitAt 1969289214 (fun _ => 2) (splitAt 1969918113 (fun _ => 9) (fun _ => 22))))
     (splitAt 1973567904
      (splitAt 1970066093 (fun _ => 9) (splitAt 1973549349 (fun _ => 44) (fun _ => 16)))
      (splitAt 1973924409 (fun _ => 2) (splitAt 1975978223 (fun _ => 42) (fun _ => 48)))))))
def section1977469988 : ℕ → ℕ :=
  (splitAt 2010770823
   (splitAt 1992588243
    (splitAt 1987062768
     (splitAt 1980179604
      (splitAt 1979709804 (fun _ => 22) (fun _ => 26))
      (splitAt 1983301784 (fun _ => 32) (splitAt 1984999413 (fun _ => 36) (fun _ => 30))))
     (splitAt 1988091833
      (splitAt 1987947243 (fun _ => 38) (fun _ => 16))
      (splitAt 1989116103 (fun _ => 0) (splitAt 1990844174 (fun _ => 16) (fun _ => 0)))))
    (splitAt 1999394514
     (splitAt 1993661154
      (splitAt 1993215599 (fun _ => 18) (fun _ => 0))
      (splitAt 1993982748 (fun _ => 40) (splitAt 1994112969 (fun _ => 16) (fun _ => 14))))
     (splitAt 2000630979
      (splitAt 1999866978 (fun _ => 22) (splitAt 2000594724 (fun _ => 46) (fun _ => 18)))
      (splitAt 2003523408 (fun _ => 12) (splitAt 2010247124 (fun _ => 14) (fun _ => 20))))))
   (splitAt 2025791009
    (splitAt 2023026803
     (splitAt 2012770944
      (splitAt 2011088009 (fun _ => 18) (fun _ => 16))
      (splitAt 2013005484 (fun _ => 0) (splitAt 2013974354 (fun _ => 22) (fun _ => 24))))
     (splitAt 2023765328
      (splitAt 2023313894 (fun _ => 2) (fun _ => 36))
      (splitAt 2023852619 (fun _ => 46) (splitAt 2024736534 (fun _ => 0) (fun _ => 32)))))
    (splitAt 2037521738
     (splitAt 2033664974
      (splitAt 2027680368 (fun _ => 16) (fun _ => 36))
      (splitAt 2036668884 (fun _ => 2) (splitAt 2037068534 (fun _ => 5) (fun _ => 0))))
     (splitAt 2043451958
      (splitAt 2037933744 (fun _ => 2) (splitAt 2042246708 (fun _ => 44) (fun _ => 12)))
      (splitAt 2043628829 (fun _ => 2) (splitAt 2045724933 (fun _ => 30) (fun _ => 14)))))))
def section2046332673 : ℕ → ℕ :=
  (splitAt 2067401588
   (splitAt 2060998784
    (splitAt 2054412008
     (splitAt 2049472908
      (splitAt 2048253303 (fun _ => 16) (fun _ => 36))
      (splitAt 2050572314 (fun _ => 42) (splitAt 2051247963 (fun _ => 32) (fun _ => 24))))
     (splitAt 2056338429
      (splitAt 2054623583 (fun _ => 30) (fun _ => 18))
      (splitAt 2058618804 (fun _ => 16) (splitAt 2059119599 (fun _ => 36) (fun _ => 26)))))
    (splitAt 2064814358
     (splitAt 2061290483
      (splitAt 2061169593 (fun _ => 16) (fun _ => 30))
      (splitAt 2062700283 (fun _ => 18) (splitAt 2063387438 (fun _ => 2) (fun _ => 44))))
     (splitAt 2065825013
      (splitAt 2065547813 (fun _ => 2) (fun _ => 0))
      (splitAt 2065834614 (fun _ => 12) (splitAt 2065950059 (fun _ => 38) (fun _ => 5))))))
   (splitAt 2082163694
    (splitAt 2078217404
     (splitAt 2071409813
      (splitAt 2070784053 (fun _ => 2) (fun _ => 38))
      (splitAt 2074477578 (fun _ => 22) (splitAt 2075765319 (fun _ => 0) (fun _ => 46))))
     (splitAt 2079486668
      (splitAt 2078237009 (fun _ => 44) (fun _ => 11))
      (splitAt 2080633958 (fun _ => 44) (splitAt 2080694163 (fun _ => 46) (fun _ => 16)))))
    (splitAt 2086067069
     (splitAt 2083596879
      (splitAt 2082573834 (fun _ => 38) (fun _ => 0))
      (splitAt 2084711328 (fun _ => 48) (splitAt 2085747083 (fun _ => 26) (fun _ => 0))))
     (splitAt 2087303019
      (splitAt 2086379384 (fun _ => 2) (splitAt 2086941084 (fun _ => 0) (fun _ => 18)))
      (splitAt 2087690523 (fun _ => 22) (splitAt 2090341043 (fun _ => 0) (fun _ => 14)))))))
def section2090668214 : ℕ → ℕ :=
  (splitAt 2116249599
   (splitAt 2101995233
    (splitAt 2099485383
     (splitAt 2097464348
      (splitAt 2092623314 (fun _ => 46) (fun _ => 2))
      (splitAt 2097928623 (fun _ => 42) (splitAt 2098396473 (fun _ => 2) (fun _ => 38))))
     (splitAt 2100043274
      (splitAt 2099683229 (fun _ => 2) (fun _ => 16))
      (splitAt 2101192518 (fun _ => 42) (splitAt 2101900778 (fun _ => 2) (fun _ => 44)))))
    (splitAt 2109077924
     (splitAt 2105739038
      (splitAt 2103234404 (fun _ => 30) (fun _ => 20))
      (splitAt 2105762423 (fun _ => 38) (splitAt 2106459003 (fun _ => 2) (fun _ => 14))))
     (splitAt 2110552628
      (splitAt 2110243748 (fun _ => 22) (fun _ => 0))
      (splitAt 2111553663 (fun _ => 12) (splitAt 2114950299 (fun _ => 2) (fun _ => 28))))))
   (splitAt 2124840428
    (splitAt 2121153734
     (splitAt 2119955373
      (splitAt 2118302363 (fun _ => 22) (fun _ => 46))
      (splitAt 2120299829 (fun _ => 22) (splitAt 2120571483 (fun _ => 11) (fun _ => 22))))
     (splitAt 2122850384
      (splitAt 2121350793 (fun _ => 16) (fun _ => 36))
      (splitAt 2123611224 (fun _ => 16) (splitAt 2124467114 (fun _ => 0) (fun _ => 2)))))
    (splitAt 2129756729
     (splitAt 2126387163
      (splitAt 2125553283 (fun _ => 14) (fun _ => 12))
      (splitAt 2128658298 (fun _ => 0) (splitAt 2128663229 (fun _ => 2) (fun _ => 36))))
     (splitAt 2134462239
      (splitAt 2130032034 (fun _ => 2) (splitAt 2131422414 (fun _ => 20) (fun _ => 2)))
      (splitAt 2134518099 (fun _ => 36) (splitAt 2134660448 (fun _ => 2) (fun _ => 26)))))))
def section2136089529 : ℕ → ℕ :=
  (splitAt 2164305668
   (splitAt 2147075823
    (splitAt 2143643723
     (splitAt 2138079554
      (splitAt 2136788463 (fun _ => 6) (fun _ => 2))
      (splitAt 2140282053 (fun _ => 0) (splitAt 2143312808 (fun _ => 18) (fun _ => 22))))
     (splitAt 2146280288
      (splitAt 2145286073 (fun _ => 14) (fun _ => 11))
      (splitAt 2146564319 (fun _ => 22) (splitAt 2146721189 (fun _ => 42) (fun _ => 0)))))
    (splitAt 2155197594
     (splitAt 2149650648
      (splitAt 2147705243 (fun _ => 18) (fun _ => 2))
      (splitAt 2150613749 (fun _ => 16) (splitAt 2153315108 (fun _ => 34) (fun _ => 2))))
     (splitAt 2156923403
      (splitAt 2156115684 (fun _ => 22) (fun _ => 28))
      (splitAt 2159911304 (fun _ => 2) (splitAt 2162901039 (fun _ => 22) (fun _ => 34))))))
   (splitAt 2176164188
    (splitAt 2169520673
     (splitAt 2167535183
      (splitAt 2165800779 (fun _ => 20) (fun _ => 2))
      (splitAt 2168736764 (fun _ => 18) (splitAt 2169459849 (fun _ => 2) (fun _ => 32))))
     (splitAt 2170514883
      (splitAt 2170119294 (fun _ => 46) (fun _ => 11))
      (splitAt 2171120369 (fun _ => 46) (splitAt 2175158783 (fun _ => 38) (fun _ => 2)))))
    (splitAt 2182815744
     (splitAt 2177893869
      (splitAt 2177456019 (fun _ => 6) (fun _ => 14))
      (splitAt 2181673533 (fun _ => 46) (splitAt 2181891864 (fun _ => 44) (fun _ => 48))))
     (splitAt 2186845239
      (splitAt 2186036199 (fun _ => 36) (splitAt 2186485758 (fun _ => 2) (fun _ => 0)))
      (splitAt 2186963294 (fun _ => 2) (splitAt 2188469798 (fun _ => 14) (fun _ => 36)))))))
def section2189800053 : ℕ → ℕ :=
  (splitAt 2231314703
   (splitAt 2212606659
    (splitAt 2202654318
     (splitAt 2198804829
      (splitAt 2192668013 (fun _ => 20) (fun _ => 14))
      (splitAt 2200946958 (fun _ => 20) (splitAt 2202401418 (fun _ => 30) (fun _ => 22))))
     (splitAt 2204338308
      (splitAt 2203093233 (fun _ => 26) (fun _ => 0))
      (splitAt 2210971809 (fun _ => 42) (splitAt 2211911489 (fun _ => 36) (fun _ => 32)))))
    (splitAt 2225104154
     (splitAt 2216631578
      (splitAt 2216473943 (fun _ => 16) (fun _ => 38))
      (splitAt 2223624134 (fun _ => 18) (splitAt 2223694029 (fun _ => 0) (fun _ => 46))))
     (splitAt 2227073748
      (splitAt 2226256494 (fun _ => 34) (splitAt 2226890474 (fun _ => 18) (fun _ => 28)))
      (splitAt 2229041568 (fun _ => 16) (splitAt 2229206828 (fun _ => 22) (fun _ => 2))))))
   (splitAt 2239727564
    (splitAt 2234847204
     (splitAt 2232979964
      (splitAt 2232222234 (fun _ => 46) (fun _ => 42))
      (splitAt 2233383213 (fun _ => 36) (splitAt 2234032229 (fun _ => 14) (fun _ => 36))))
     (splitAt 2238766833
      (splitAt 2237822193 (fun _ => 18) (fun _ => 2))
      (splitAt 2238835499 (fun _ => 38) (splitAt 2239195728 (fun _ => 0) (fun _ => 28)))))
    (splitAt 2245872003
     (splitAt 2241477789
      (splitAt 2240078094 (fun _ => 0) (fun _ => 12))
      (splitAt 2243492624 (fun _ => 42) (splitAt 2244759353 (fun _ => 18) (fun _ => 0))))
     (splitAt 2252578304
      (splitAt 2249322968 (fun _ => 2) (splitAt 2250938043 (fun _ => 20) (fun _ => 38)))
      (splitAt 2253149829 (fun _ => 0) (splitAt 2253865229 (fun _ => 38) (fun _ => 24)))))))
def section2254856504 : ℕ → ℕ :=
  (splitAt 2297916684
   (splitAt 2280626948
    (splitAt 2260239168
     (splitAt 2256669384
      (splitAt 2254982004 (fun _ => 48) (fun _ => 11))
      (splitAt 2256806279 (fun _ => 20) (splitAt 2259025899 (fun _ => 38) (fun _ => 32))))
     (splitAt 2266712784
      (splitAt 2261958543 (fun _ => 0) (fun _ => 2))
      (splitAt 2267644388 (fun _ => 32) (splitAt 2268700749 (fun _ => 12) (fun _ => 22)))))
    (splitAt 2291881989
     (splitAt 2285357603
      (splitAt 2282274113 (fun _ => 5) (fun _ => 34))
      (splitAt 2288530113 (fun _ => 16) (splitAt 2290094058 (fun _ => 12) (fun _ => 16))))
     (splitAt 2295178058
      (splitAt 2294070539 (fun _ => 0) (fun _ => 20))
      (splitAt 2295431294 (fun _ => 0) (splitAt 2297620964 (fun _ => 22) (fun _ => 6))))))
   (splitAt 2316549333
    (splitAt 2305913099
     (splitAt 2302398614
      (splitAt 2298361259 (fun _ => 12) (fun _ => 40))
      (splitAt 2303990393 (fun _ => 2) (splitAt 2305344438 (fun _ => 0) (fun _ => 32))))
     (splitAt 2308027059
      (splitAt 2307842108 (fun _ => 0) (fun _ => 44))
      (splitAt 2308647738 (fun _ => 0) (splitAt 2309119934 (fun _ => 46) (fun _ => 42)))))
    (splitAt 2324477493
     (splitAt 2317342304
      (splitAt 2317076388 (fun _ => 16) (fun _ => 2))
      (splitAt 2318193539 (fun _ => 12) (splitAt 2321878379 (fun _ => 28) (fun _ => 0))))
     (splitAt 2330842274
      (splitAt 2328894563 (fun _ => 2) (splitAt 2329937418 (fun _ => 18) (fun _ => 32)))
      (splitAt 2333940443 (fun _ => 2) (splitAt 2333950049 (fun _ => 16) (fun _ => 44)))))))
def section2334433113 : ℕ → ℕ :=
  (splitAt 2362356189
   (splitAt 2350793928
    (splitAt 2342033628
     (splitAt 2336996309
      (splitAt 2335080414 (fun _ => 20) (fun _ => 22))
      (splitAt 2339370119 (fun _ => 2) (splitAt 2339914689 (fun _ => 0) (fun _ => 10))))
     (splitAt 2342795004
      (splitAt 2342676819 (fun _ => 7) (fun _ => 38))
      (splitAt 2348034399 (fun _ => 36) (splitAt 2350649243 (fun _ => 0) (fun _ => 38)))))
    (splitAt 2354468093
     (splitAt 2351844198
      (splitAt 2351334834 (fun _ => 24) (fun _ => 28))
      (splitAt 2352947639 (fun _ => 20) (splitAt 2353303839 (fun _ => 0) (fun _ => 2))))
     (splitAt 2356561433
      (splitAt 2354965449 (fun _ => 38) (fun _ => 42))
      (splitAt 2358000173 (fun _ => 16) (splitAt 2360781959 (fun _ => 7) (fun _ => 8))))))
   (splitAt 2369458749
    (splitAt 2363686224
     (splitAt 2362790903
      (splitAt 2362715544 (fun _ => 44) (fun _ => 0))
      (splitAt 2362901559 (fun _ => 16) (splitAt 2362987713 (fun _ => 4) (fun _ => 16))))
     (splitAt 2365075829
      (splitAt 2364164838 (fun _ => 2) (fun _ => 32))
      (splitAt 2365747809 (fun _ => 34) (splitAt 2368418754 (fun _ => 16) (fun _ => 11)))))
    (splitAt 2376526208
     (splitAt 2376104369
      (splitAt 2374211879 (fun _ => 42) (fun _ => 22))
      (splitAt 2376198743 (fun _ => 36) (splitAt 2376488858 (fun _ => 42) (fun _ => 16))))
     (splitAt 2378272953
      (splitAt 2377481663 (fun _ => 48) (splitAt 2378017499 (fun _ => 32) (fun _ => 38)))
      (splitAt 2378801684 (fun _ => 14) (splitAt 2379935873 (fun _ => 0) (fun _ => 16)))))))
def section2380099899 : ℕ → ℕ :=
  (splitAt 2421217733
   (splitAt 2405629818
    (splitAt 2394871838
     (splitAt 2387838824
      (splitAt 2381661674 (fun _ => 12) (fun _ => 7))
      (splitAt 2390852363 (fun _ => 46) (splitAt 2392525779 (fun _ => 20) (fun _ => 5))))
     (splitAt 2398072919
      (splitAt 2398006809 (fun _ => 38) (fun _ => 16))
      (splitAt 2399454278 (fun _ => 40) (splitAt 2403540228 (fun _ => 34) (fun _ => 26)))))
    (splitAt 2415890573
     (splitAt 2412352313
      (splitAt 2410964894 (fun _ => 2) (fun _ => 34))
      (splitAt 2414103864 (fun _ => 40) (splitAt 2414818989 (fun _ => 24) (fun _ => 22))))
     (splitAt 2416279604
      (splitAt 2416045359 (fun _ => 34) (fun _ => 42))
      (splitAt 2416280703 (fun _ => 16) (splitAt 2416360718 (fun _ => 2) (fun _ => 0))))))
   (splitAt 2435022608
    (splitAt 2429934194
     (splitAt 2423817008
      (splitAt 2423312913 (fun _ => 20) (fun _ => 0))
      (splitAt 2424380558 (fun _ => 18) (splitAt 2425720673 (fun _ => 34) (fun _ => 22))))
     (splitAt 2431199943
      (splitAt 2431170588 (fun _ => 34) (fun _ => 2))
      (splitAt 2432123684 (fun _ => 12) (splitAt 2433273288 (fun _ => 18) (fun _ => 22)))))
    (splitAt 2441852474
     (splitAt 2437927403
      (splitAt 2437472109 (fun _ => 12) (fun _ => 38))
      (splitAt 2438365193 (fun _ => 12) (splitAt 2441401443 (fun _ => 16) (fun _ => 42))))
     (splitAt 2449739199
      (splitAt 2447978489 (fun _ => 32) (splitAt 2448723333 (fun _ => 38) (fun _ => 20)))
      (splitAt 2452137228 (fun _ => 12) (splitAt 2453768658 (fun _ => 30) (fun _ => 0)))))))
def section2454136004 : ℕ → ℕ :=
  (splitAt 2480941013
   (splitAt 2467777419
    (splitAt 2462145698
     (splitAt 2456359934
      (splitAt 2455942598 (fun _ => 18) (fun _ => 0))
      (splitAt 2459293008 (fun _ => 8) (splitAt 2459642808 (fun _ => 2) (fun _ => 22))))
     (splitAt 2462612493
      (splitAt 2462397429 (fun _ => 14) (fun _ => 2))
      (splitAt 2463594879 (fun _ => 22) (splitAt 2464106663 (fun _ => 12) (fun _ => 0)))))
    (splitAt 2472295194
     (splitAt 2470602384
      (splitAt 2470136433 (fun _ => 2) (fun _ => 7))
      (splitAt 2471751359 (fun _ => 34) (splitAt 2472160829 (fun _ => 24) (fun _ => 16))))
     (splitAt 2474785308
      (splitAt 2472419103 (fun _ => 2) (splitAt 2472921063 (fun _ => 14) (fun _ => 16)))
      (splitAt 2477792844 (fun _ => 2) (splitAt 2479627778 (fun _ => 6) (fun _ => 2))))))
   (splitAt 2491889498
    (splitAt 2486031569
     (splitAt 2483818509
      (splitAt 2483696399 (fun _ => 0) (fun _ => 34))
      (splitAt 2484505079 (fun _ => 22) (splitAt 2484871209 (fun _ => 12) (fun _ => 2))))
     (splitAt 2487783099
      (splitAt 2486986908 (fun _ => 38) (fun _ => 16))
      (splitAt 2490282368 (fun _ => 32) (splitAt 2490966914 (fun _ => 12) (fun _ => 40)))))
    (splitAt 2497736484
     (splitAt 2495186033
      (splitAt 2494312569 (fun _ => 38) (fun _ => 2))
      (splitAt 2495216274 (fun _ => 36) (splitAt 2496689039 (fun _ => 16) (fun _ => 40))))
     (splitAt 2502867684
      (splitAt 2498482718 (fun _ => 30) (splitAt 2502733319 (fun _ => 14) (fun _ => 44)))
      (splitAt 2504426264 (fun _ => 20) (splitAt 2505059079 (fun _ => 26) (fun _ => 38)))))))
def section2507372688 : ℕ → ℕ :=
  (splitAt 2536928888
   (splitAt 2524008209
    (splitAt 2511398573
     (splitAt 2509602713
      (splitAt 2507941874 (fun _ => 14) (fun _ => 2))
      (splitAt 2509662978 (fun _ => 12) (splitAt 2510034128 (fun _ => 40) (fun _ => 32))))
     (splitAt 2515401074
      (splitAt 2513448368 (fun _ => 16) (fun _ => 42))
      (splitAt 2519365254 (fun _ => 12) (splitAt 2519870778 (fun _ => 14) (fun _ => 12)))))
    (splitAt 2529534963
     (splitAt 2525393658
      (splitAt 2525318474 (fun _ => 0) (fun _ => 12))
      (splitAt 2525520944 (fun _ => 0) (splitAt 2527611104 (fun _ => 42) (fun _ => 2))))
     (splitAt 2532227693
      (splitAt 2530192898 (fun _ => 40) (fun _ => 12))
      (splitAt 2533078098 (fun _ => 2) (splitAt 2536597544 (fun _ => 32) (fun _ => 2))))))
   (splitAt 2549762378
    (splitAt 2542265409
     (splitAt 2538413568
      (splitAt 2537845074 (fun _ => 18) (fun _ => 22))
      (splitAt 2540837334 (fun _ => 40) (splitAt 2541318089 (fun _ => 34) (fun _ => 11))))
     (splitAt 2543091894
      (splitAt 2542876544 (fun _ => 42) (fun _ => 6))
      (splitAt 2544772038 (fun _ => 16) (splitAt 2548260519 (fun _ => 22) (fun _ => 40)))))
    (splitAt 2556560634
     (splitAt 2550828434
      (splitAt 2550333819 (fun _ => 18) (fun _ => 6))
      (splitAt 2554781094 (fun _ => 20) (splitAt 2556194883 (fun _ => 12) (fun _ => 0))))
     (splitAt 2561869958
      (splitAt 2560679384 (fun _ => 40) (splitAt 2561843604 (fun _ => 32) (fun _ => 12)))
      (splitAt 2562117059 (fun _ => 32) (splitAt 2565289328 (fun _ => 0) (fun _ => 20)))))))
def section2568113513 : ℕ → ℕ :=
  (splitAt 2589506768
   (splitAt 2581731458
    (splitAt 2576067249
     (splitAt 2573118048
      (splitAt 2572186509 (fun _ => 5) (fun _ => 2))
      (splitAt 2573493078 (fun _ => 24) (splitAt 2575709819 (fun _ => 32) (fun _ => 2))))
     (splitAt 2580005414
      (splitAt 2578132338 (fun _ => 42) (fun _ => 2))
      (splitAt 2580194223 (fun _ => 20) (splitAt 2581553273 (fun _ => 6) (fun _ => 28)))))
    (splitAt 2584419518
     (splitAt 2583326909
      (splitAt 2582669583 (fun _ => 14) (fun _ => 36))
      (splitAt 2583626343 (fun _ => 16) (splitAt 2583986613 (fun _ => 12) (fun _ => 42))))
     (splitAt 2584498098
      (splitAt 2584449858 (fun _ => 36) (fun _ => 30))
      (splitAt 2588220369 (fun _ => 20) (splitAt 2589346013 (fun _ => 38) (fun _ => 42))))))
   (splitAt 2611489529
    (splitAt 2600289809
     (splitAt 2594496098
      (splitAt 2590204143 (fun _ => 16) (fun _ => 22))
      (splitAt 2597979458 (fun _ => 10) (splitAt 2598363149 (fun _ => 22) (fun _ => 18))))
     (splitAt 2604520014
      (splitAt 2600587638 (fun _ => 2) (fun _ => 12))
      (splitAt 2606562483 (fun _ => 22) (splitAt 2606656824 (fun _ => 26) (fun _ => 2)))))
    (splitAt 2617677788
     (splitAt 2615353974
      (splitAt 2613719028 (fun _ => 32) (fun _ => 0))
      (splitAt 2616031448 (fun _ => 16) (splitAt 2616560868 (fun _ => 18) (fun _ => 16))))
     (splitAt 2623484663
      (splitAt 2620339778 (fun _ => 34) (splitAt 2622955209 (fun _ => 0) (fun _ => 46)))
      (splitAt 2626304088 (fun _ => 12) (splitAt 2626522934 (fun _ => 16) (fun _ => 2)))))))
def section2630870888 : ℕ → ℕ :=
  (splitAt 2655354744
   (splitAt 2640161129
    (splitAt 2637268844
     (splitAt 2632725489
      (splitAt 2630935799 (fun _ => 28) (fun _ => 0))
      (splitAt 2635719219 (fun _ => 2) (splitAt 2636760089 (fun _ => 4) (fun _ => 28))))
     (splitAt 2638183923
      (splitAt 2637784443 (fun _ => 2) (fun _ => 22))
      (splitAt 2638620569 (fun _ => 0) (splitAt 2638737399 (fun _ => 2) (fun _ => 0)))))
    (splitAt 2652085349
     (splitAt 2646604413
      (splitAt 2643606698 (fun _ => 16) (fun _ => 0))
      (splitAt 2649787688 (fun _ => 46) (splitAt 2649979418 (fun _ => 16) (fun _ => 30))))
     (splitAt 2653592349
      (splitAt 2652608558 (fun _ => 0) (fun _ => 26))
      (splitAt 2654725544 (fun _ => 38) (splitAt 2655168033 (fun _ => 44) (fun _ => 18))))))
   (splitAt 2666030463
    (splitAt 2661029348
     (splitAt 2655986769
      (splitAt 2655388484 (fun _ => 8) (fun _ => 16))
      (splitAt 2658154098 (fun _ => 12) (splitAt 2660256783 (fun _ => 18) (fun _ => 2))))
     (splitAt 2662859784
      (splitAt 2661645929 (fun _ => 12) (fun _ => 38))
      (splitAt 2663039958 (fun _ => 2) (splitAt 2665688618 (fun _ => 40) (fun _ => 20)))))
    (splitAt 2672836859
     (splitAt 2669560728
      (splitAt 2666648213 (fun _ => 14) (fun _ => 34))
      (splitAt 2670610019 (fun _ => 0) (splitAt 2670907818 (fun _ => 2) (fun _ => 46))))
     (splitAt 2678781569
      (splitAt 2674274754 (fun _ => 10) (splitAt 2677778409 (fun _ => 26) (fun _ => 2)))
      (splitAt 2682374933 (fun _ => 0) (splitAt 2683290374 (fun _ => 11) (fun _ => 2)))))))
def section2683821369 : ℕ → ℕ :=
  (splitAt 2701032758
   (splitAt 2693783069
    (splitAt 2688414759
     (splitAt 2684402249
      (splitAt 2684347694 (fun _ => 20) (fun _ => 0))
      (splitAt 2684481503 (fun _ => 18) (splitAt 2685356009 (fun _ => 24) (fun _ => 32))))
     (splitAt 2689070018
      (splitAt 2688873173 (fun _ => 28) (fun _ => 0))
      (splitAt 2689570224 (fun _ => 8) (splitAt 2692000089 (fun _ => 16) (fun _ => 24)))))
    (splitAt 2697510639
     (splitAt 2695985619
      (splitAt 2694985293 (fun _ => 18) (fun _ => 9))
      (splitAt 2696699178 (fun _ => 42) (splitAt 2696787399 (fun _ => 0) (fun _ => 2))))
     (splitAt 2700181899
      (splitAt 2699735348 (fun _ => 40) (fun _ => 46))
      (splitAt 2700637574 (fun _ => 0) (splitAt 2700776064 (fun _ => 2) (fun _ => 8))))))
   (splitAt 2717178398
    (splitAt 2705628473
     (splitAt 2702477393
      (splitAt 2701280199 (fun _ => 14) (fun _ => 42))
      (splitAt 2703013194 (fun _ => 14) (splitAt 2705081069 (fun _ => 38) (fun _ => 0))))
     (splitAt 2714859693
      (splitAt 2711123193 (fun _ => 10) (fun _ => 0))
      (splitAt 2715643929 (fun _ => 40) (splitAt 2716846139 (fun _ => 2) (fun _ => 16)))))
    (splitAt 2724794958
     (splitAt 2718856754
      (splitAt 2717869838 (fun _ => 14) (fun _ => 28))
      (splitAt 2720353934 (fun _ => 46) (splitAt 2721591269 (fun _ => 22) (fun _ => 44))))
     (splitAt 2729182673
      (splitAt 2725985084 (fun _ => 12) (splitAt 2728540854 (fun _ => 2) (fun _ => 18)))
      (splitAt 2730064829 (fun _ => 26) (splitAt 2735038469 (fun _ => 40) (fun _ => 20)))))))
def section2737287123 : ℕ → ℕ :=
  (splitAt 2762441138
   (splitAt 2748421629
    (splitAt 2741640503
     (splitAt 2737550988
      (splitAt 2737467014 (fun _ => 0) (fun _ => 12))
      (splitAt 2737721469 (fun _ => 16) (splitAt 2739958979 (fun _ => 0) (fun _ => 2))))
     (splitAt 2743718744
      (splitAt 2742286733 (fun _ => 8) (fun _ => 14))
      (splitAt 2745019074 (fun _ => 38) (splitAt 2746385364 (fun _ => 0) (fun _ => 32)))))
    (splitAt 2756788449
     (splitAt 2750473133
      (splitAt 2749046598 (fun _ => 2) (fun _ => 14))
      (splitAt 2751784208 (fun _ => 2) (splitAt 2754119783 (fun _ => 0) (fun _ => 14))))
     (splitAt 2759584658
      (splitAt 2759560374 (fun _ => 0) (fun _ => 38))
      (splitAt 2759788224 (fun _ => 28) (splitAt 2761954083 (fun _ => 0) (fun _ => 2))))))
   (splitAt 2776812974
    (splitAt 2768609534
     (splitAt 2764552404
      (splitAt 2763403169 (fun _ => 14) (fun _ => 9))
      (splitAt 2765570798 (fun _ => 24) (splitAt 2766769499 (fun _ => 16) (fun _ => 12))))
     (splitAt 2770482453
      (splitAt 2770007669 (fun _ => 9) (fun _ => 0))
      (splitAt 2773641189 (fun _ => 10) (splitAt 2775301748 (fun _ => 34) (fun _ => 0)))))
    (splitAt 2781917754
     (splitAt 2779705364
      (splitAt 2778289049 (fun _ => 20) (fun _ => 36))
      (splitAt 2780848709 (fun _ => 0) (splitAt 2781109739 (fun _ => 16) (fun _ => 40))))
     (splitAt 2787255539
      (splitAt 2785762464 (fun _ => 0) (splitAt 2786102834 (fun _ => 14) (fun _ => 2)))
      (splitAt 2788182513 (fun _ => 18) (splitAt 2790268163 (fun _ => 38) (fun _ => 2)))))))
def section2790705764 : ℕ → ℕ :=
  (splitAt 2811955599
   (splitAt 2798359958
    (splitAt 2794742748
     (splitAt 2792027828
      (splitAt 2791250469 (fun _ => 24) (fun _ => 40))
      (splitAt 2792769879 (fun _ => 0) (splitAt 2793574058 (fun _ => 14) (fun _ => 24))))
     (splitAt 2796801774
      (splitAt 2794823789 (fun _ => 10) (fun _ => 14))
      (splitAt 2797647734 (fun _ => 32) (splitAt 2798236784 (fun _ => 0) (fun _ => 2)))))
    (splitAt 2806557359
     (splitAt 2798774468
      (splitAt 2798760918 (fun _ => 46) (fun _ => 30))
      (splitAt 2804433039 (fun _ => 14) (splitAt 2805816398 (fun _ => 18) (fun _ => 0))))
     (splitAt 2808085194
      (splitAt 2807168289 (fun _ => 4) (fun _ => 0))
      (splitAt 2811333438 (fun _ => 10) (splitAt 2811715004 (fun _ => 30) (fun _ => 32))))))
   (splitAt 2823668229
    (splitAt 2819723898
     (splitAt 2816781044
      (splitAt 2813390214 (fun _ => 22) (fun _ => 14))
      (splitAt 2818526853 (fun _ => 42) (splitAt 2819596679 (fun _ => 26) (fun _ => 46))))
     (splitAt 2820974438
      (splitAt 2820686174 (fun _ => 4) (fun _ => 38))
      (splitAt 2820992703 (fun _ => 18) (splitAt 2822888994 (fun _ => 26) (fun _ => 16)))))
    (splitAt 2829067974
     (splitAt 2828047814
      (splitAt 2827867863 (fun _ => 2) (fun _ => 46))
      (splitAt 2828247333 (fun _ => 7) (splitAt 2828550603 (fun _ => 32) (fun _ => 44))))
     (splitAt 2835861894
      (splitAt 2832225989 (fun _ => 14) (splitAt 2832494798 (fun _ => 28) (fun _ => 7)))
      (splitAt 2836241828 (fun _ => 4) (splitAt 2837950068 (fun _ => 12) (fun _ => 20)))))))
def section2838597498 : ℕ → ℕ :=
  (splitAt 2869206039
   (splitAt 2850137553
    (splitAt 2842032809
     (splitAt 2839550583
      (splitAt 2838961563 (fun _ => 2) (fun _ => 34))
      (splitAt 2841356088 (fun _ => 38) (splitAt 2841698433 (fun _ => 16) (fun _ => 14))))
     (splitAt 2844752099
      (splitAt 2842470479 (fun _ => 2) (fun _ => 22))
      (splitAt 2845015149 (fun _ => 26) (splitAt 2847652869 (fun _ => 9) (fun _ => 2)))))
    (splitAt 2860559273
     (splitAt 2857994328
      (splitAt 2855484468 (fun _ => 14) (fun _ => 20))
      (splitAt 2858278523 (fun _ => 14) (splitAt 2858368548 (fun _ => 26) (fun _ => 24))))
     (splitAt 2866052189
      (splitAt 2860921938 (fun _ => 44) (fun _ => 46))
      (splitAt 2867660798 (fun _ => 40) (splitAt 2869103129 (fun _ => 16) (fun _ => 12))))))
   (splitAt 2881406064
    (splitAt 2874264579
     (splitAt 2870915163
      (splitAt 2870104239 (fun _ => 38) (fun _ => 0))
      (splitAt 2873470964 (fun _ => 2) (splitAt 2873534498 (fun _ => 0) (fun _ => 44))))
     (splitAt 2878408314
      (splitAt 2875103054 (fun _ => 36) (fun _ => 24))
      (splitAt 2878448333 (fun _ => 16) (splitAt 2880431904 (fun _ => 0) (fun _ => 14)))))
    (splitAt 2888125119
     (splitAt 2884265204
      (splitAt 2882721578 (fun _ => 2) (fun _ => 16))
      (splitAt 2885678444 (fun _ => 2) (splitAt 2887583123 (fun _ => 32) (fun _ => 2))))
     (splitAt 2891850584
      (splitAt 2889173273 (fun _ => 22) (splitAt 2891746814 (fun _ => 34) (fun _ => 26)))
      (splitAt 2892033183 (fun _ => 0) (splitAt 2892905124 (fun _ => 48) (fun _ => 0)))))))
def section2893326063 : ℕ → ℕ :=
  (splitAt 2926289174
   (splitAt 2902250108
    (splitAt 2897911643
     (splitAt 2896374824
      (splitAt 2896292544 (fun _ => 16) (fun _ => 2))
      (splitAt 2897177448 (fun _ => 32) (splitAt 2897885783 (fun _ => 16) (fun _ => 14))))
     (splitAt 2900347494
      (splitAt 2898853668 (fun _ => 34) (fun _ => 22))
      (splitAt 2900815094 (fun _ => 14) (splitAt 2902225818 (fun _ => 18) (fun _ => 22)))))
    (splitAt 2916305984
     (splitAt 2911222004
      (splitAt 2906774759 (fun _ => 36) (fun _ => 12))
      (splitAt 2911420073 (fun _ => 0) (splitAt 2913136023 (fun _ => 34) (fun _ => 6))))
     (splitAt 2918709224
      (splitAt 2916359093 (fun _ => 14) (splitAt 2918334398 (fun _ => 0) (fun _ => 2)))
      (splitAt 2922950753 (fun _ => 0) (splitAt 2924725118 (fun _ => 36) (fun _ => 2))))))
   (splitAt 2941190628
    (splitAt 2927774768
     (splitAt 2926888029
      (splitAt 2926685123 (fun _ => 20) (fun _ => 14))
      (splitAt 2927276084 (fun _ => 34) (splitAt 2927386968 (fun _ => 2) (fun _ => 6))))
     (splitAt 2930509083
      (splitAt 2928628404 (fun _ => 16) (fun _ => 0))
      (splitAt 2931686214 (fun _ => 18) (splitAt 2933109044 (fun _ => 14) (fun _ => 16)))))
    (splitAt 2948953574
     (splitAt 2946424689
      (splitAt 2943848709 (fun _ => 0) (fun _ => 2))
      (splitAt 2947521819 (fun _ => 14) (splitAt 2948951969 (fun _ => 44) (fun _ => 18))))
     (splitAt 2952999429
      (splitAt 2949013163 (fun _ => 14) (splitAt 2949202443 (fun _ => 2) (fun _ => 20)))
      (splitAt 2953621778 (fun _ => 16) (splitAt 2954401028 (fun _ => 46) (fun _ => 30)))))))
def section2956781198 : ℕ → ℕ :=
  (splitAt 2980118339
   (splitAt 2966713869
    (splitAt 2960571149
     (splitAt 2957126933
      (splitAt 2957100783 (fun _ => 22) (fun _ => 2))
      (splitAt 2959610969 (fun _ => 22) (splitAt 2960436213 (fun _ => 8) (fun _ => 36))))
     (splitAt 2964874449
      (splitAt 2963912709 (fun _ => 0) (fun _ => 24))
      (splitAt 2964994923 (fun _ => 0) (splitAt 2966003534 (fun _ => 18) (fun _ => 40)))))
    (splitAt 2969350139
     (splitAt 2967503459
      (splitAt 2967292473 (fun _ => 34) (fun _ => 0))
      (splitAt 2967623628 (fun _ => 34) (splitAt 2967661058 (fun _ => 14) (fun _ => 48))))
     (splitAt 2975009709
      (splitAt 2969993828 (fun _ => 28) (fun _ => 2))
      (splitAt 2978876054 (fun _ => 0) (splitAt 2979117638 (fun _ => 32) (fun _ => 40))))))
   (splitAt 2997149349
    (splitAt 2991114819
     (splitAt 2987657019
      (splitAt 2984933049 (fun _ => 24) (fun _ => 44))
      (splitAt 2990670288 (fun _ => 20) (splitAt 2990744939 (fun _ => 8) (fun _ => 36))))
     (splitAt 2992138058
      (splitAt 2991132594 (fun _ => 16) (fun _ => 32))
      (splitAt 2993874639 (fun _ => 18) (splitAt 2995358013 (fun _ => 42) (fun _ => 0)))))
    (splitAt 3002976149
     (splitAt 2999404844
      (splitAt 2997303309 (fun _ => 2) (fun _ => 0))
      (splitAt 3001304523 (fun _ => 40) (splitAt 3002103353 (fun _ => 14) (fun _ => 42))))
     (splitAt 3009831284
      (splitAt 3003472094 (fun _ => 9) (splitAt 3005827209 (fun _ => 26) (fun _ => 34)))
      (splitAt 3011330103 (fun _ => 44) (splitAt 3015147543 (fun _ => 16) (fun _ => 14)))))))
def section3017106918 : ℕ → ℕ :=
  (splitAt 3044423688
   (splitAt 3028020489
    (splitAt 3025237149
     (splitAt 3022172678
      (splitAt 3019193583 (fun _ => 26) (fun _ => 46))
      (splitAt 3022503393 (fun _ => 30) (splitAt 3022591824 (fun _ => 14) (fun _ => 36))))
     (splitAt 3026398274
      (splitAt 3025477089 (fun _ => 2) (fun _ => 0))
      (splitAt 3026562548 (fun _ => 34) (splitAt 3027106418 (fun _ => 0) (fun _ => 44)))))
    (splitAt 3038858814
     (splitAt 3031500999
      (splitAt 3031316888 (fun _ => 14) (fun _ => 16))
      (splitAt 3036446793 (fun _ => 2) (splitAt 3037133948 (fun _ => 26) (fun _ => 22))))
     (splitAt 3041728853
      (splitAt 3040848083 (fun _ => 20) (fun _ => 34))
      (splitAt 3042220253 (fun _ => 0) (splitAt 3042358314 (fun _ => 2) (fun _ => 10))))))
   (splitAt 3065925189
    (splitAt 3052139253
     (splitAt 3045800594
      (splitAt 3044728598 (fun _ => 38) (fun _ => 12))
      (splitAt 3048032549 (fun _ => 38) (splitAt 3051429614 (fun _ => 40) (fun _ => 32))))
     (splitAt 3061943378
      (splitAt 3059996784 (fun _ => 36) (fun _ => 12))
      (splitAt 3063853263 (fun _ => 2) (splitAt 3065203769 (fun _ => 34) (fun _ => 10)))))
    (splitAt 3074591718
     (splitAt 3070314489
      (splitAt 3066275268 (fun _ => 2) (fun _ => 26))
      (splitAt 3073364268 (fun _ => 28) (splitAt 3073642793 (fun _ => 22) (fun _ => 2))))
     (splitAt 3076392813
      (splitAt 3074697089 (fun _ => 38) (splitAt 3076183364 (fun _ => 12) (fun _ => 24)))
      (splitAt 3081128733 (fun _ => 0) (splitAt 3082497453 (fun _ => 38) (fun _ => 18)))))))
def section3085662809 : ℕ → ℕ :=
  (splitAt 3109969839
   (splitAt 3097201289
    (splitAt 3090247389
     (splitAt 3088441974
      (splitAt 3088030199 (fun _ => 0) (fun _ => 38))
      (splitAt 3089871164 (fun _ => 44) (splitAt 3089971299 (fun _ => 18) (fun _ => 38))))
     (splitAt 3091472573
      (splitAt 3091025163 (fun _ => 26) (fun _ => 32))
      (splitAt 3092886983 (fun _ => 20) (splitAt 3094924688 (fun _ => 0) (fun _ => 44)))))
    (splitAt 3101653434
     (splitAt 3098272704
      (splitAt 3098109968 (fun _ => 30) (fun _ => 26))
      (splitAt 3100465853 (fun _ => 0) (splitAt 3100567173 (fun _ => 9) (fun _ => 0))))
     (splitAt 3104225079
      (splitAt 3102673488 (fun _ => 26) (fun _ => 20))
      (splitAt 3104715213 (fun _ => 14) (splitAt 3108239453 (fun _ => 2) (fun _ => 18))))))
   (splitAt 3123157769
    (splitAt 3117495843
     (splitAt 3112516593
      (splitAt 3111564143 (fun _ => 16) (fun _ => 48))
      (splitAt 3112563834 (fun _ => 38) (splitAt 3113444978 (fun _ => 12) (fun _ => 38))))
     (splitAt 3119434854
      (splitAt 3118202654 (fun _ => 36) (fun _ => 32))
      (splitAt 3120424029 (fun _ => 28) (splitAt 3120735119 (fun _ => 12) (fun _ => 2)))))
    (splitAt 3130709118
     (splitAt 3126348839
      (splitAt 3125554089 (fun _ => 18) (fun _ => 7))
      (splitAt 3127114064 (fun _ => 42) (splitAt 3129469179 (fun _ => 36) (fun _ => 20))))
     (splitAt 3132602933
      (splitAt 3131453544 (fun _ => 46) (splitAt 3131935959 (fun _ => 36) (fun _ => 11)))
      (splitAt 3132884829 (fun _ => 42) (splitAt 3134288049 (fun _ => 0) (fun _ => 2)))))))
def section3136737704 : ℕ → ℕ :=
  (splitAt 3160098113
   (splitAt 3145708269
    (splitAt 3142857813
     (splitAt 3139035114
      (splitAt 3137262669 (fun _ => 22) (fun _ => 30))
      (splitAt 3141025944 (fun _ => 2) (splitAt 3142622709 (fun _ => 4) (fun _ => 18))))
     (splitAt 3143992644
      (splitAt 3143882268 (fun _ => 0) (fun _ => 16))
      (splitAt 3144489119 (fun _ => 8) (splitAt 3145588749 (fun _ => 38) (fun _ => 26)))))
    (splitAt 3149208083
     (splitAt 3147395678
      (splitAt 3146763419 (fun _ => 12) (fun _ => 14))
      (splitAt 3147892584 (fun _ => 0) (splitAt 3149096589 (fun _ => 2) (fun _ => 46))))
     (splitAt 3152668904
      (splitAt 3150435444 (fun _ => 20) (splitAt 3152142593 (fun _ => 8) (fun _ => 2)))
      (splitAt 3153975218 (fun _ => 14) (splitAt 3155138588 (fun _ => 24) (fun _ => 2))))))
   (splitAt 3173027013
    (splitAt 3165301619
     (splitAt 3162632814
      (splitAt 3161049024 (fun _ => 34) (fun _ => 6))
      (splitAt 3164091663 (fun _ => 16) (splitAt 3165127544 (fun _ => 12) (fun _ => 18))))
     (splitAt 3166297433
      (splitAt 3165483528 (fun _ => 38) (fun _ => 22))
      (splitAt 3169324748 (fun _ => 44) (splitAt 3172116539 (fun _ => 2) (fun _ => 38)))))
    (splitAt 3183722388
     (splitAt 3176184678
      (splitAt 3175468259 (fun _ => 0) (fun _ => 42))
      (splitAt 3183372078 (fun _ => 2) (splitAt 3183480629 (fun _ => 11) (fun _ => 28))))
     (splitAt 3187536693
      (splitAt 3185886039 (fun _ => 18) (splitAt 3187314494 (fun _ => 16) (fun _ => 2)))
      (splitAt 3188047403 (fun _ => 0) (splitAt 3190837008 (fun _ => 48) (fun _ => 18)))))))
def section3192764748 : ℕ → ℕ :=
  (splitAt 3220408653
   (splitAt 3203756808
    (splitAt 3198880988
     (splitAt 3192932633
      (splitAt 3192859724 (fun _ => 12) (fun _ => 18))
      (splitAt 3196831118 (fun _ => 36) (splitAt 3197595809 (fun _ => 22) (fun _ => 34))))
     (splitAt 3200332608
      (splitAt 3200288774 (fun _ => 30) (fun _ => 18))
      (splitAt 3201361734 (fun _ => 32) (splitAt 3203332239 (fun _ => 30) (fun _ => 22)))))
    (splitAt 3213849188
     (splitAt 3204925308
      (splitAt 3204658083 (fun _ => 0) (fun _ => 26))
      (splitAt 3207883019 (fun _ => 0) (splitAt 3211917408 (fun _ => 14) (fun _ => 16))))
     (splitAt 3216853323
      (splitAt 3215660789 (fun _ => 20) (fun _ => 14))
      (splitAt 3217292993 (fun _ => 32) (splitAt 3218680574 (fun _ => 12) (fun _ => 18))))))
   (splitAt 3230686008
    (splitAt 3223318968
     (splitAt 3221339028
      (splitAt 3220763009 (fun _ => 36) (fun _ => 9))
      (splitAt 3222262019 (fun _ => 12) (splitAt 3222955934 (fun _ => 6) (fun _ => 18))))
     (splitAt 3226189439
      (splitAt 3224564438 (fun _ => 34) (fun _ => 0))
      (splitAt 3229382189 (fun _ => 2) (splitAt 3230307539 (fun _ => 18) (fun _ => 0)))))
    (splitAt 3233884589
     (splitAt 3231339759
      (splitAt 3231216879 (fun _ => 34) (fun _ => 48))
      (splitAt 3231343313 (fun _ => 4) (splitAt 3233361408 (fun _ => 10) (fun _ => 0))))
     (splitAt 3236955038
      (splitAt 3234455133 (fun _ => 44) (splitAt 3236824008 (fun _ => 2) (fun _ => 42)))
      (splitAt 3238103468 (fun _ => 38) (splitAt 3243696698 (fun _ => 2) (fun _ => 18)))))))
def section3245023178 : ℕ → ℕ :=
  (splitAt 3265072953
   (splitAt 3256887069
    (splitAt 3252407858
     (splitAt 3247561268
      (splitAt 3246718529 (fun _ => 32) (fun _ => 12))
      (splitAt 3250643954 (fun _ => 32) (splitAt 3251560233 (fun _ => 2) (fun _ => 22))))
     (splitAt 3252890489
      (splitAt 3252516003 (fun _ => 12) (fun _ => 34))
      (splitAt 3253446149 (fun _ => 42) (splitAt 3255878934 (fun _ => 30) (fun _ => 38)))))
    (splitAt 3260629379
     (splitAt 3259101209
      (splitAt 3257654703 (fun _ => 2) (fun _ => 14))
      (splitAt 3259342884 (fun _ => 44) (splitAt 3260450529 (fun _ => 16) (fun _ => 30))))
     (splitAt 3261638123
      (splitAt 3261255879 (fun _ => 0) (fun _ => 18))
      (splitAt 3263994533 (fun _ => 14) (splitAt 3264411899 (fun _ => 2) (fun _ => 46))))))
   (splitAt 3279268013
    (splitAt 3274364699
     (splitAt 3266089713
      (splitAt 3265574303 (fun _ => 0) (fun _ => 42))
      (splitAt 3270928794 (fun _ => 44) (splitAt 3273038603 (fun _ => 2) (fun _ => 18))))
     (splitAt 3276290969
      (splitAt 3275344233 (fun _ => 0) (fun _ => 18))
      (splitAt 3276489123 (fun _ => 0) (splitAt 3277876919 (fun _ => 30) (fun _ => 2)))))
    (splitAt 3281055239
     (splitAt 3279535943
      (splitAt 3279497139 (fun _ => 0) (fun _ => 11))
      (splitAt 3279853554 (fun _ => 26) (splitAt 3279923238 (fun _ => 16) (fun _ => 7))))
     (splitAt 3283301193
      (splitAt 3282214329 (fun _ => 2) (splitAt 3283217058 (fun _ => 22) (fun _ => 18)))
      (splitAt 3283360694 (fun _ => 32) (splitAt 3283959434 (fun _ => 18) (fun _ => 2)))))))
def section3286686849 : ℕ → ℕ :=
  (splitAt 3314081724
   (splitAt 3303211548
    (splitAt 3298977143
     (splitAt 3290885948
      (splitAt 3289011803 (fun _ => 0) (fun _ => 6))
      (splitAt 3293270264 (fun _ => 36) (splitAt 3296639288 (fun _ => 46) (fun _ => 32))))
     (splitAt 3299713473
      (splitAt 3299168478 (fun _ => 40) (fun _ => 2))
      (splitAt 3300653853 (fun _ => 18) (splitAt 3302760533 (fun _ => 44) (fun _ => 4)))))
    (splitAt 3309005189
     (splitAt 3304079118
      (splitAt 3303457694 (fun _ => 18) (fun _ => 0))
      (splitAt 3304930839 (fun _ => 22) (splitAt 3306572588 (fun _ => 12) (fun _ => 32))))
     (splitAt 3311129358
      (splitAt 3309698228 (fun _ => 46) (fun _ => 6))
      (splitAt 3311913903 (fun _ => 46) (splitAt 3314004593 (fun _ => 30) (fun _ => 40))))))
   (splitAt 3328499979
    (splitAt 3319847669
     (splitAt 3317709764
      (splitAt 3315684384 (fun _ => 2) (fun _ => 9))
      (splitAt 3318266289 (fun _ => 48) (splitAt 3319402623 (fun _ => 0) (fun _ => 46))))
     (splitAt 3323788844
      (splitAt 3321864168 (fun _ => 18) (fun _ => 26))
      (splitAt 3327801659 (fun _ => 38) (splitAt 3328479464 (fun _ => 46) (fun _ => 40)))))
    (splitAt 3337296918
     (splitAt 3332305478
      (splitAt 3329793528 (fun _ => 14) (fun _ => 2))
      (splitAt 3332339868 (fun _ => 42) (splitAt 3336305828 (fun _ => 12) (fun _ => 2))))
     (splitAt 3342557418
      (splitAt 3338310504 (fun _ => 48) (splitAt 3339993083 (fun _ => 0) (fun _ => 48)))
      (splitAt 3342718808 (fun _ => 24) (splitAt 3345031874 (fun _ => 42) (fun _ => 46)))))))
def section3348382343 : ℕ → ℕ :=
  (splitAt 3376094283
   (splitAt 3364418729
    (splitAt 3358506653
     (splitAt 3349781888
      (splitAt 3349562388 (fun _ => 26) (fun _ => 22))
      (splitAt 3351458273 (fun _ => 0) (splitAt 3357688299 (fun _ => 38) (fun _ => 12))))
     (splitAt 3362367038
      (splitAt 3361013238 (fun _ => 0) (fun _ => 40))
      (splitAt 3364056014 (fun _ => 0) (splitAt 3364072604 (fun _ => 46) (fun _ => 0)))))
    (splitAt 3370184094
     (splitAt 3365454489
      (splitAt 3364656159 (fun _ => 38) (fun _ => 24))
      (splitAt 3367444218 (fun _ => 34) (splitAt 3369831759 (fun _ => 42) (fun _ => 0))))
     (splitAt 3374368239
      (splitAt 3372094184 (fun _ => 40) (splitAt 3373200639 (fun _ => 16) (fun _ => 38)))
      (splitAt 3374816643 (fun _ => 22) (splitAt 3375163584 (fun _ => 14) (fun _ => 10))))))
   (splitAt 3397299519
    (splitAt 3393708479
     (splitAt 3382243449
      (splitAt 3379309094 (fun _ => 32) (fun _ => 0))
      (splitAt 3382886168 (fun _ => 2) (splitAt 3391759404 (fun _ => 24) (fun _ => 22))))
     (splitAt 3394346613
      (splitAt 3394246578 (fun _ => 0) (fun _ => 46))
      (splitAt 3394914324 (fun _ => 48) (splitAt 3395455928 (fun _ => 0) (fun _ => 30)))))
    (splitAt 3399824493
     (splitAt 3398866653
      (splitAt 3397806389 (fun _ => 24) (fun _ => 14))
      (splitAt 3399347544 (fun _ => 44) (splitAt 3399521388 (fun _ => 0) (fun _ => 36))))
     (splitAt 3400125768
      (splitAt 3399838668 (fun _ => 32) (splitAt 3399855918 (fun _ => 28) (fun _ => 24)))
      (splitAt 3400180418 (fun _ => 12) (splitAt 3400244463 (fun _ => 5) (fun _ => 8)))))))
def tag : ℕ → ℕ :=
  (splitAt 1634222508 (splitAt 811847309 (splitAt 356087624 (splitAt 165836813 (splitAt 67427889 (splitAt 17467634 section71664 section17467634) (splitAt 116715638 section67427889 section116715638)) (splitAt 255637004 (splitAt 213326703 section165836813 section213326703) (splitAt 300290484 section255637004 section300290484))) (splitAt 595817859 (splitAt 474712184 (splitAt 411279474 section356087624 section411279474) (splitAt 529390659 section474712184 section529390659)) (splitAt 703403834 (splitAt 644456913 section595817859 section644456913) (splitAt 755893409 section703403834 section755893409)))) (splitAt 1236970968 (splitAt 1027195593 (splitAt 914399274 (splitAt 854007644 section811847309 section854007644) (splitAt 965536304 section914399274 section965536304)) (splitAt 1124387019 (splitAt 1078049114 section1027195593 section1078049114) (splitAt 1176731829 section1124387019 section1176731829))) (splitAt 1434632474 (splitAt 1336076534 (splitAt 1288117619 section1236970968 section1288117619) (splitAt 1387193738 section1336076534 section1387193738)) (splitAt 1521114914 (splitAt 1479714278 section1434632474 section1479714278) (splitAt 1578971433 section1521114914 section1578971433))))) (splitAt 2507372688 (splitAt 2046332673 (splitAt 1824483603 (splitAt 1727204399 (splitAt 1682519543 section1634222508 section1682519543) (splitAt 1771728968 section1727204399 section1771728968)) (splitAt 1911097344 (splitAt 1866052713 section1824483603 section1866052713) (splitAt 1977469988 section1911097344 section1977469988))) (splitAt 2254856504 (splitAt 2136089529 (splitAt 2090668214 section2046332673 section2090668214) (splitAt 2189800053 section2136089529 section2189800053)) (splitAt 2380099899 (splitAt 2334433113 section2254856504 section2334433113) (splitAt 2454136004 section2380099899 section2454136004)))) (splitAt 2956781198 (splitAt 2737287123 (splitAt 2630870888 (splitAt 2568113513 section2507372688 section2568113513) (splitAt 2683821369 section2630870888 section2683821369)) (splitAt 2838597498 (splitAt 2790705764 section2737287123 section2790705764) (splitAt 2893326063 section2838597498 section2893326063))) (splitAt 3192764748 (splitAt 3085662809 (splitAt 3017106918 section2956781198 section3017106918) (splitAt 3136737704 section3085662809 section3136737704)) (splitAt 3286686849 (splitAt 3245023178 section3192764748 section3245023178) (splitAt 3348382343 section3286686849 section3348382343))))))

def labelled (i : ℕ) (l : List ℕ) := l.all fun j => tag j / 2 == i

def canCross (i : ℕ) (j : ℕ) : Prop :=
  48 ≤ tag j ∨ tag j / 4 = 1 ∧ tag j % 2 = i / 2 ∨ tag j / 4 = 2 ∧ tag j % 2 = i % 2

instance (i j : ℕ) : Decidable (canCross i j) := by unfold canCross; infer_instance

def allowed (i : ℕ) (l : List ℕ) := l.all fun j => decide (canCross i j)

end Families
end LP01
