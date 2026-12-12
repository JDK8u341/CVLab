import CVLab.FrontShortTailPhase

namespace CVLab.FrontSixth.History.ShortTailCount

open PeriodicColumns
open FrontFifth.History (ShortCode phaseOf OrdinalCode)
open FrontFifth.History.InteriorMixed (Prepared Shape)
open FrontFifth.History.ShortTail (Profile profiles phasePrepared phaseResponses)

/-- Nonzero replay masks. Each row is checked against the packed replay. -/
private def masks (high : Bool) (phase : Fin 4) : List (Nat × PackedSixth 96) :=
  (if high then
    (#v[
      [(10,⟨0#96,0#96,0#96,0#96,0#96,15032385536#96⟩),
       (12,⟨0#96,0#96,0#96,30064771072#96,0#96,57982058496#96⟩),
       (16,⟨0#96,0#96,0#96,0#96,120259084288#96,34359738368#96⟩),
       (17,⟨0#96,0#96,0#96,103079215104#96,257698037760#96,438086664192#96⟩),
       (18,⟨0#96,0#96,240518168576#96,292057776128#96,0#96,558345748480#96⟩),
       (19,⟨0#96,0#96,309237645312#96,566935683072#96,0#96,1108101562368#96⟩),
       (20,⟨0#96,481036337152#96,584115552256#96,1116691496960#96,137438953472#96,2207613190144#96⟩)],
      [(8,⟨0#96,0#96,0#96,0#96,0#96,4294967296#96⟩),
       (10,⟨0#96,0#96,0#96,8589934592#96,8589934592#96,36507222016#96⟩),
       (14,⟨0#96,0#96,0#96,0#96,34359738368#96,120259084288#96⟩),
       (15,⟨0#96,0#96,0#96,0#96,154618822656#96,283467841536#96⟩),
       (16,⟨0#96,0#96,68719476736#96,240518168576#96,240518168576#96,0#96⟩),
       (18,⟨0#96,137438953472#96,481036337152#96,1065151889408#96,0#96,0#96⟩),
       (19,⟨0#96,0#96,0#96,1133871366144#96,0#96,0#96⟩),
       (20,⟨0#96,0#96,0#96,2233382993920#96,274877906944#96,274877906944#96⟩)],
      [(8,⟨0#96,0#96,0#96,0#96,0#96,21474836480#96⟩),
       (12,⟨0#96,0#96,0#96,0#96,0#96,120259084288#96⟩),
       (14,⟨0#96,0#96,0#96,240518168576#96,0#96,171798691840#96⟩),
       (16,⟨0#96,0#96,481036337152#96,584115552256#96,584115552256#96,481036337152#96⟩),
       (19,⟨0#96,0#96,0#96,0#96,0#96,824633720832#96⟩),
       (20,⟨0#96,0#96,1924145348608#96,0#96,1374389534720#96,1374389534720#96⟩)],
      [(10,⟨0#96,0#96,0#96,0#96,0#96,34359738368#96⟩),
       (12,⟨0#96,0#96,0#96,68719476736#96,68719476736#96,171798691840#96⟩),
       (14,⟨0#96,0#96,137438953472#96,481036337152#96,721554505728#96,721554505728#96⟩),
       (18,⟨0#96,0#96,549755813888#96,549755813888#96,1374389534720#96,0#96⟩),
       (19,⟨0#96,0#96,1649267441664#96,2473901162496#96,4123168604160#96,2473901162496#96⟩),
       (20,⟨0#96,1099511627776#96,3848290697216#96,7421703487488#96,8521215115264#96,5772436045824#96⟩)]
    ] : Vector (List (Nat × PackedSixth 96)) 4)
  else
    (#v[
      [(10,⟨0#96,0#96,0#96,0#96,0#96,15032385536#96⟩),
       (12,⟨0#96,0#96,0#96,30064771072#96,36507222016#96,36507222016#96⟩),
       (16,⟨0#96,0#96,0#96,0#96,120259084288#96,0#96⟩),
       (17,⟨0#96,0#96,0#96,103079215104#96,154618822656#96,103079215104#96⟩),
       (18,⟨0#96,0#96,240518168576#96,292057776128#96,292057776128#96,292057776128#96⟩),
       (19,⟨0#96,0#96,309237645312#96,566935683072#96,566935683072#96,566935683072#96⟩),
       (20,⟨0#96,481036337152#96,584115552256#96,1116691496960#96,1116691496960#96,1116691496960#96⟩)],
      [(8,⟨0#96,0#96,0#96,0#96,0#96,4294967296#96⟩),
       (10,⟨0#96,0#96,0#96,8589934592#96,30064771072#96,45097156608#96⟩),
       (14,⟨0#96,0#96,0#96,0#96,34359738368#96,34359738368#96⟩),
       (15,⟨0#96,0#96,0#96,0#96,103079215104#96,154618822656#96⟩),
       (16,⟨0#96,0#96,68719476736#96,240518168576#96,360777252864#96,1022202216448#96⟩),
       (17,⟨0#96,0#96,0#96,0#96,876173328384#96,1984274890752#96⟩),
       (18,⟨0#96,137438953472#96,481036337152#96,1065151889408#96,1700807049216#96,3908420239360#96⟩),
       (19,⟨0#96,0#96,0#96,1133871366144#96,3350074490880#96,7756710936576#96⟩),
       (20,⟨0#96,0#96,0#96,2233382993920#96,6648609374208#96,15453292331008#96⟩)],
      [(8,⟨0#96,0#96,0#96,0#96,30064771072#96,0#96⟩),
       (13,⟨0#96,0#96,0#96,0#96,0#96,103079215104#96⟩),
       (14,⟨0#96,0#96,0#96,240518168576#96,0#96,558345748480#96⟩),
       (15,⟨0#96,0#96,0#96,0#96,0#96,1417339207680#96⟩),
       (16,⟨0#96,0#96,481036337152#96,584115552256#96,1116691496960#96,2345052143616#96⟩),
       (17,⟨0#96,0#96,0#96,0#96,3350074490880#96,5025111736320#96⟩),
       (18,⟨0#96,0#96,0#96,0#96,6648609374208#96,9972914061312#96⟩),
       (19,⟨0#96,0#96,0#96,0#96,13245679140864#96,19868518711296#96⟩),
       (20,⟨0#96,0#96,1924145348608#96,0#96,26439818674176#96,39659728011264#96⟩)],
      [(6,⟨0#96,0#96,0#96,0#96,8589934592#96,8589934592#96⟩),
       (12,⟨0#96,0#96,0#96,68719476736#96,68719476736#96,68719476736#96⟩),
       (14,⟨0#96,0#96,137438953472#96,481036337152#96,1065151889408#96,1116691496960#96⟩),
       (15,⟨0#96,0#96,0#96,0#96,0#96,3350074490880#96⟩),
       (16,⟨0#96,0#96,0#96,0#96,0#96,6648609374208#96⟩),
       (17,⟨0#96,0#96,0#96,0#96,0#96,13245679140864#96⟩),
       (18,⟨0#96,0#96,549755813888#96,549755813888#96,549755813888#96,26439818674176#96⟩),
       (19,⟨0#96,0#96,1649267441664#96,2473901162496#96,1649267441664#96,52828097740800#96⟩),
       (20,⟨0#96,1099511627776#96,3848290697216#96,7421703487488#96,3848290697216#96,106704167501824#96⟩)]
    ] : Vector (List (Nat × PackedSixth 96)) 4)
  )[phase.val]

def checkedRow (high : Bool) (phase : Fin 4) (w : Fin 21) : PackedSixth 96 :=
  (((masks high phase).find? (fun row => row.1 == w.val)).map Prod.snd).getD ⟨0,0,0,0,0,0⟩

def fields {w : Nat} (row : PackedSixth w) : List (BitVec w) :=
  [row.front,row.second,row.third,row.fourth,row.fifth,row.sixth]

theorem fields_injective {a b : PackedSixth w} (eq : fields a = fields b) : a = b := by
  cases a
  cases b
  simp only [fields,List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

theorem phase_cases (phase : Fin 4) : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 := by
  have bound := phase.isLt
  have value : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 ∨ phase.val = 3 := by omega
  rcases value with a | b | c | d
  · exact .inl (Fin.ext a)
  · exact .inr (.inl (Fin.ext b))
  · exact .inr (.inr (.inl (Fin.ext c)))
  · exact .inr (.inr (.inr (Fin.ext d)))

instance : DecidableEq Signature := fun a b =>
  if h : a.1 = b.1 ∧ a.2 = b.2 then isTrue (Prod.ext h.1 h.2)
  else isFalse (fun eq => h ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)

def packedIndex (high : Bool) (phase : Fin 4) : ShortCode → Signature :=
  packedKey phase (checkedRow high phase)

@[nospecialize] def movingProfiles [DecidableEq α] (index : ShortCode → α) : List Profile :=
  profiles.filter fun shape => (phasePrepared index shape).lastInWindow.isSome

@[nospecialize] def movingShapes [DecidableEq α] (index : ShortCode → α) : List (Shape α) :=
  (movingProfiles index).map (fun shape => (phasePrepared index shape).shape)

def shapeCount (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[21,28,28,15] : Vector Nat 4)[phase.val]
  else (#v[21,28,28,28] : Vector Nat 4)[phase.val]

private def bits (r : Response) : List Bool :=
  [r.1.1.1.1.1,r.1.1.1.1.2,r.1.1.1.2,r.1.1.2,r.1.2,r.2]

private theorem bits_inj {a b : Response} (eq : bits a = bits b) : a = b := by
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := a
  obtain ⟨⟨⟨⟨⟨b1,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩ := b
  simp only [bits,List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

private theorem flatten_inj {a b : List Response}
    (eq : a.flatMap bits = b.flatMap bits) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs => simp [bits] at eq
  | cons x xs ih =>
    cases b with
    | nil => simp [bits] at eq
    | cons y ys =>
      simp only [List.flatMap_cons] at eq
      have sameHead := congrArg (List.take 6) eq
      have sameTail := congrArg (List.drop 6) eq
      have take (r : Response) (rest : List Bool) : (bits r ++ rest).take 6 = bits r := by
        rw [List.take_append_of_le_length (by simp [bits])]
        rfl
      have drop (r : Response) (rest : List Bool) : (bits r ++ rest).drop 6 = rest := by
        simpa only [bits,List.length_cons,List.length_nil] using (List.drop_left (l₁ := bits r) (l₂ := rest))
      rw [take,take] at sameHead
      rw [drop,drop] at sameTail
      rw [bits_inj sameHead,ih sameTail]

private def binary : List Bool → Nat
  | [] => 1
  | b::rest => 2*binary rest+b.toNat

private theorem binary_pos (l : List Bool) : 0 < binary l := by
  induction l with
  | nil => decide
  | cons bit rest ih => simp only [binary]; omega

private theorem binary_inj {a b : List Bool} (eq : binary a = binary b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons bit l =>
      have := binary_pos l
      simp only [binary] at eq
      omega
  | cons first rest ih =>
    cases b with
    | nil =>
      have := binary_pos rest
      simp only [binary] at eq
      omega
    | cons second tail =>
      have aDigit : first.toNat ≤ 1 := by cases first <;> decide
      have bDigit : second.toNat ≤ 1 := by cases second <;> decide
      simp only [binary] at eq
      have same : binary rest = binary tail := by omega
      rw [ih same]
      have digit : first.toNat = second.toNat := by omega
      cases first <;> cases second <;> simp [Bool.toNat] at digit ⊢

def fingerprint (s : Signature) : Nat :=
  7*binary (s.2.toList.flatMap bits)+s.1.val

theorem fingerprint_inj (a b : Signature) (eq : fingerprint a = fingerprint b) : a = b := by
  have aBound := a.1.isLt
  have bBound := b.1.isLt
  unfold fingerprint at eq
  exact Prod.ext (Fin.ext (by omega)) (Vector.toList_inj.mp (flatten_inj (binary_inj (by omega))))

private theorem prepare_index_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (injective : ∀ a b, f a = f b → a = b) (index : ShortCode → α) (shape : Profile) :
    phasePrepared (f ∘ index) shape = (phasePrepared index shape).map f := by
  have responses : phaseResponses (f ∘ index) shape = (phaseResponses index shape).map f := by
    apply Vector.ext
    intro j within
    simp only [phaseResponses,Vector.getElem_map,Vector.getElem_ofFn,Function.comp_apply]
  unfold phasePrepared
  rw [responses,FrontFifth.History.InteriorMixed.prepareResponses_map f injective]

theorem movingShapes_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (injective : ∀ a b, f a = f b → a = b) (index : ShortCode → α) :
    movingShapes (f ∘ index) = (movingShapes index).map (Shape.map f) := by
  have groups : movingProfiles (f ∘ index) = movingProfiles index := by
    unfold movingProfiles
    apply List.filter_congr
    intro shape _
    rw [prepare_index_map f injective,Prepared.map_last]
  unfold movingShapes
  rw [groups,List.map_map]
  apply List.map_congr_left
  intro shape _
  simp only [prepare_index_map f injective,Prepared.map_shape,Function.comp_apply]

def stamp (shape : Shape Nat) : Nat :=
  shape.events.foldl (fun acc entry => (acc*1301081+entry.1*65537+entry.2) % (2^61-1)) shape.initial

def stamps (high : Bool) (phase : Fin 4) : List Nat :=
  (movingShapes (fun code => fingerprint (packedIndex high phase code))).map stamp

/-- Fingerprints of the nonconstant shapes. The verifier recomputes
    these values, then checks distinctness, so collisions cannot be accepted. -/
def stampCertificate (high : Bool) (phase : Fin 4) : List Nat :=
  (if high then
    (#v[
      [360880728145638673,1345825821293617032,241227281439764523,2009137088004996550,904538548151144041,2105783017510985483,1697434587019354731,980928734127442434,264422881235530137,1853760037557311791,1821685985726095056,1638135099096357199,1454584212466619342,1271033325836881485,1087482439207143628,1797323038752950808,1613772152123212951,1430221265493475094,1246670378863737237,1063119492233999380,879568605604261523],
      [57128886665210785,977052942193978018,1174339233704832133,1413857136012585092,755990368988957402,98123601965329712,281861309946940414,1483105779306781856,378507239452929347,1579751708812770789,2216441594024702171,1640893145422552856,1065344696820403541,489796248218254226,2220090808829798862,1821211998430883640,1637661111801145783,1454110225171407926,1270559338541670069,1087008451911932212,903457565282194355,1978263310949801973,1978265003762871616,1978266696575941259,1978268389389010902,1978270082202080545,1978271775015150188,1978273467828219831],
      [147295109030482980,1527996386803680537,1350889452411033883,1772859339263304024,1595752404870657370,1418645470478010716,307047300347686769,129940365955040115,2258676440776087412,2081569506383440758,1797323209291890380,1613772322662152523,1430221436032414666,1246670549402676809,1063119662772938952,1978263310949816085,1978265003762885728,1978266696575955371,1978268389389025014,1978270082202094657,1978271775015164300,1978263310949801973,1978265003762871616,1978266696575941259,1978268389389010902,1978270082202080545,1978271775015150188,1978273467828219831],
      [277748102124323081,734990485097427944,557883550704781290,1315668568360347757,740120119758198442,164571671156049127,136160421253188499,1866454981864733135,1290906533262583820,715358084660434505,454257703450847229,2184552264062391865,1609003815460242550,1033455366858093235,457906918255943920]
    ] : Vector (List Nat) 4)
  else
    (#v[
      [117259903835646460,665072894478933820,1866317363838775262,242659161461602360,1972953722073146996,1397405273470997681,1827005027894280689,1643454141264542832,1459903254634804975,1276352368005067118,1833440870646982640,1649889984017244783,1466339097387506926,1282788210757769069,1099237324128031212,1797512633671029640,1613961747041291783,1430410860411553926,1246859973781816069,1063309087152078212,879758200522340355],
      [604605992029032968,1923804584549755567,2121090876060609682,2059882300838910039,1402015533815282349,744148766791654659,1331705532303964303,756157083701814988,180608635099665673,1910903195711210309,292797480628086135,1882134636949867789,1165628784057955492,449122931166043195,2038460087487824849,1821401593348962472,1637850706719224615,1454299820089486758,1270748933459748901,1087198046830011044,903647160200273187,1978263310949801973,1978265003762871616,1978266696575941259,1978268389389010902,1978270082202080545,1978271775015150188,1978273467828219831],
      [1644073017834226682,2078063308762172949,973464768908320440,1110583692395945033,5985152542092524,1207229621901933966,1763186551210225092,658588011356372583,1859832480716214025,755233940862361516,499367622763812692,315816736134074835,132265849504336978,2254557972088293072,2071007085458555215,1994993484084056409,1891637396334546542,1788281308585036675,1684925220835526808,1581569133086016941,1478213045336507074,1978263310949801861,1978265003762871504,1978266696575941147,1978268389389010790,1978270082202080433,1978271775015150076,1978273467828219719],
      [1293151061414546166,692476599452170347,1893721068812011789,906979779521302491,331431330919153176,2061725891530697812,1218193410155332145,642644961553182830,67096512951033515,1797391073562578151,341759121135195160,158208234505457303,2280500357089413397,2096949470459675540,1913398583829937683,1994993654622092701,1891637566872582834,1788281479123072967,1684925391373563100,1581569303624053233,1478213215874543366,1978263310949802085,1978265003762871728,1978266696575941371,1978268389389011014,1978270082202080657,1978271775015150300,1978273467828219943]
    ] : Vector (List Nat) 4)
  )[phase.val]


theorem stampCertificate_checked (high : Bool) (phase : Fin 4) :
    (stampCertificate high phase).length = shapeCount high phase ∧ (stampCertificate high phase).Nodup := by
  rcases phase_cases phase with rfl | rfl | rfl | rfl <;> cases high <;> decide +kernel

end CVLab.FrontSixth.History.ShortTailCount
