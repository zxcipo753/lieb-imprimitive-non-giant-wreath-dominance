# Optional GAP provenance audit for verification/verify_all.py against PrimGrp v3.4.4.
# Run from repository root via: gap -q verification/check_primgrp_provenance.g
# Checks all 188 small non-giant actions (degrees 5..32) and all 2,496 middle-range
# non-giant actions (degrees 33..450), including explicit IDs behind the 1,669 affine
# and 203 product-action aggregate counts, all 624 residual (id, order, transitivity,
# off-diagonal pair-orbit) tuples, and the 11 special projective/symplectic records.

if LoadPackage("primgrp") = fail then Error("PrimGrp package required"); fi;
Print("PrimGrp version: ", InstalledPackageVersion("primgrp"), "\n");

Check := function(cond, msg)
  if not cond then Error(msg); fi;
end;

# 1. Explicit PrimGrp v3.4.4 ID lists for the 1,669 middle-range affine actions (ONanScottType = "1")
AFFINE_IDS := [
  [37, [1..9]],
  [41, [1..8]],
  [43, [1..8]],
  [47, [1..4]],
  [49, [1..33]],
  [53, [1..6]],
  [59, [1..4]],
  [61, [1..12]],
  [64, [1..64]],
  [67, [1..8]],
  [71, [1..8]],
  [73, [1..12]],
  [79, [1..8]],
  [81, [1..145]],
  [83, [1..4]],
  [89, [1..8]],
  [97, [1..12]],
  [101, [1..9]],
  [103, [1..8]],
  [107, [1..4]],
  [109, [1..12]],
  [113, [1..10]],
  [121, Concatenation([1..46],[56..57])],
  [125, Concatenation([1..25],[38..45])],
  [127, [1..12]],
  [128, [1..3]],
  [131, [1..8]],
  [137, [1..8]],
  [139, [1..8]],
  [149, [1..6]],
  [151, [1..12]],
  [157, [1..12]],
  [163, [1..10]],
  [167, [1..4]],
  [169, Concatenation([1..66],[74..75])],
  [173, [1..6]],
  [179, [1..4]],
  [181, [1..18]],
  [191, [1..8]],
  [193, [1..14]],
  [197, [1..9]],
  [199, [1..12]],
  [211, [1..16]],
  [223, [1..8]],
  [227, [1..4]],
  [229, [1..12]],
  [233, [1..8]],
  [239, [1..8]],
  [241, [1..20]],
  [243, [1..34]],
  [251, [1..8]],
  [256, [7..244]],
  [257, [7..15]],
  [263, [3..6]],
  [269, [3..8]],
  [271, [3..18]],
  [277, [3..14]],
  [281, [3..18]],
  [283, [3..10]],
  [289, [18..97]],
  [293, [3..8]],
  [307, [4..15]],
  [311, [3..10]],
  [313, [3..18]],
  [317, [3..8]],
  [331, [3..18]],
  [337, [3..22]],
  [343, [15..90]],
  [347, [3..6]],
  [349, [3..14]],
  [353, [3..14]],
  [359, [3..6]],
  [361, [7..92]],
  [367, [3..10]],
  [373, [3..14]],
  [379, [3..18]],
  [383, [3..6]],
  [389, [3..8]],
  [397, [3..20]],
  [401, [3..17]],
  [409, [3..18]],
  [419, [3..10]],
  [421, [3..26]],
  [431, [3..10]],
  [433, [3..22]],
  [439, [3..10]],
  [443, [3..10]],
  [449, [3..16]],
];

# 2. Explicit PrimGrp v3.4.4 ID lists for the 203 middle-range product actions (ONanScottType = "4c")
PRODUCT_IDS := [
  [36, [13..20]],
  [49, [34..38]],
  [64, [65..72]],
  [81, [146..153]],
  [100, [5..36]],
  [121, Concatenation([47..48],[50..53])],
  [125, [26..35]],
  [144, [6..15]],
  [169, [67..71]],
  [196, [1..8]],
  [216, [1..20]],
  [225, [1..10]],
  [256, [1..4]],
  [289, [1..15]],
  [324, [1..8]],
  [343, [1..12]],
  [361, [1..4]],
  [400, [7..14]],
  [441, Concatenation([1..19],[22..24])],
];

# Read the exact data used by the inequalities, without executing Python.
source := StringFile("verification/verify_all.py");;
Check(InstalledPackageVersion("primgrp")="3.4.4", "wrong catalogue");
CertificateRows := function(tag)
  local prefix, start, stop, record;
  prefix := Concatenation(tag, " = '''");
  start := PositionSublist(source, prefix) + Length(prefix);
  stop := PositionSublist(source, "'''", start);
  record := source{[start..stop-1]};
  return List(Filtered(SplitString(record,"\n"),line -> Length(line)>0), line -> SplitString(line," "));
end;
TransTable := [];;
for row in CertificateRows("TRANSITIVITIES") do
  TransTable[Int(row[1])] := List(row{[2..Length(row)]},Int);
od;
Decode := function(s)
  return PermList(List([1..Length(s)/2],j -> 1+IntHexString(s{[2*j-1,2*j]})));
end;
small := [];; tagged := 0;;
for row in CertificateRows("CERTIFICATES") do
  b := Int(row[1]); i := Int(row[2]);
  if b<=32 then Add(small,[b,i,Int(row[3]),TransTable[b][i]]); fi;
  if not row[4] in ["linear","alg","psl","pgl"] then
    gen := List(row{[4..Length(row)]},Decode);
    H := Group(gen);
    Check(Size(H)=Int(row[3]) and NrMovedPoints(H)=b and IsPrimitive(H)
          and PrimitiveIdentification(H)=i, "generator identification");
    tagged := tagged+1;
  fi;
od;
obs := [];;
for b in [5..32] do
  for i in [1..NrPrimitiveGroups(b)] do
    G := PrimitiveGroup(b,i);
    if not (IsNaturalAlternatingGroup(G) or IsNaturalSymmetricGroup(G)) then
      Add(obs,[b,i,Size(G),Transitivity(G,[1..b])]);
    fi;
  od;
od;
Check(Length(small)=188 and small=obs,"small catalogue or transitivity");
Print("Small records matched, raw generator lists identified: ",tagged,"\n");
# The cumulative class masses use the same canonical ASCII serialization as Python.
CycleRows := function(b,i)
  local G, counts, c, j, lengths, k, rows, t;
  G := PrimitiveGroup(b,i);
  counts := [];
  for c in ConjugacyClasses(G) do
    lengths := SortedList(Filtered(CycleLengths(Representative(c),[1..b]),x -> x>1));
    if [b,i] in [[27,10],[31,9]] then
      lengths := [Sum(lengths,x -> QuoInt(x,2))];
    fi;
    k := PositionProperty(counts,x -> x[1]=lengths);
    if k=fail then Add(counts,[lengths,Size(c)]);
    else counts[k][2] := counts[k][2]+Size(c); fi;
  od;
  rows := [];
  for t in counts do
    Add(rows,Concatenation(String(b),".",String(i),":",JoinStringsWithSeparator(
         List(t[1],String),","),"=",String(t[2]),"\n"));
  od;
  return rows;
end;
cycleRows := Concatenation(List(small,x->CycleRows(x[1],x[2])));;
Sort(cycleRows);
digest := HexSHA256(Concatenation(cycleRows));;
Check(PositionSublist(source,Concatenation("CENSUS_SHA256 = '",digest,"'"))<>fail,
      "independent small cycle census");
Print("Matched 186 cycle inventories and two rank inventories.\n");

bases := CertificateRows("BASE_DATA");;
Check(Length(bases)=20,"base count");
for row in bases do
  r := List(row,Int); b := r[1]; i := r[2]; h := (Length(r)-2)/2;
  G := PrimitiveGroup(b,i);
  Check(Transitivity(G,[1..b])>=2,"ordered pairs");
  for j in [1..h] do
    v := r[2+h+j];
    Check(Length(Orbit(G,v))=r[2+j],"base orbit");
    G := Stabilizer(G,v);
  od;
  Check(Size(G)=1,"base stabilizer");
od;
Print("All 20 ordered bases matched.\n");

aff_by_deg := []; for e in AFFINE_IDS do aff_by_deg[e[1]] := e[2]; od;
pa_by_deg := []; for e in PRODUCT_IDS do pa_by_deg[e[1]] := e[2]; od;
res_by_deg := [];; totals := [];;
for row in CertificateRows("CATALOGUE") do
  b := Int(row[1]);
  totals[b] := [Int(row[2]),Int(row[3])];
  res_by_deg[b] := [];
  for j in [4..Length(row)] do
    Add(res_by_deg[b],Concatenation([b],List(SplitString(row[j],","),Int)));
  od;
od;

tot_aff := 0; tot_pa := 0; tot_res := 0;
for b in [33..450] do
  obs_aff := []; obs_pa := []; obs_res := [];
  for i in [1..NrPrimitiveGroups(b)] do
    G := PrimitiveGroup(b, i);
    if IsNaturalAlternatingGroup(G) or IsNaturalSymmetricGroup(G) then continue; fi;
    ost := ONanScottType(G);
    if ost = "1" then
      Add(obs_aff, i);
    elif ost = "4c" then
      Add(obs_pa, i);
    else
      Add(obs_res, [b, i, Size(G), Transitivity(G, [1..b]), RankAction(G, [1..b]) - 1]);
    fi;
  od;
  exp_aff := []; if IsBound(aff_by_deg[b]) then exp_aff := aff_by_deg[b]; fi;
  exp_pa := []; if IsBound(pa_by_deg[b]) then exp_pa := pa_by_deg[b]; fi;
  exp_res := []; if IsBound(res_by_deg[b]) then exp_res := res_by_deg[b]; fi;
  if IsBound(totals[b]) then
    Check(totals[b]=[Length(obs_aff),Length(obs_pa)],"Python bucket counts");
  fi;
  Check(obs_aff = exp_aff, Concatenation("affine ID mismatch at degree ", String(b)));
  Check(obs_pa = exp_pa, Concatenation("product ID mismatch at degree ", String(b)));
  Check(obs_res = exp_res, Concatenation("residual record mismatch at degree ", String(b)));
  tot_aff := tot_aff + Length(obs_aff);
  tot_pa := tot_pa + Length(obs_pa);
  tot_res := tot_res + Length(obs_res);
od;
Check(tot_aff = 1669 and tot_pa = 203 and tot_res = 624, "middle total mismatch");

# Verify the 11 special middle-range projective and symplectic records
# Projective ambient groups: 40.5/40.6 <= PGL(4,3); 63.6=GL(6,2), 127.13=GL(7,2), 255.2=GL(8,2)
for pair in [[40,5,6065280,"PSL(4, 3)"],[40,6,12130560,"PGL(4, 3)"],
             [63,6,20158709760,"PSL(6, 2)"],[127,13,163849992929280,"L(7, 2)"],
             [255,2,5348063769211699200,"PSL(8, 2)"]] do
  G := PrimitiveGroup(pair[1], pair[2]);
  Check(Size(G) = pair[3] and ONanScottType(G) = "2" and Name(G) = pair[4], "projective ambient identity");
od;
# Projective fixed-point actions: 57.3=PGammaL(3,7), 73.14=PGammaL(3,8), 85.3/85.4<=PGammaL(4,4), 121.49=PGammaL(5,3)
for spec in [[57,3,9],[73,14,10],[85,3,22],[85,4,22],[121,49,41]] do
  G := PrimitiveGroup(spec[1], spec[2]);
  maxfix := Maximum(List(Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) > 1),
                         c -> spec[1] - NrMovedPoints(Representative(c))));
  Check(maxfix <= spec[3], Concatenation("maxfix bound failed at ", String(spec[1]), ".", String(spec[2])));
od;
# Symplectic action 120.15 = Sp(8,2) on 120 minus-type quadratic forms (max fixed points <= 64, min moved >= 56)
G120 := PrimitiveGroup(120, 15);
maxfix120 := Maximum(List(Filtered(ConjugacyClasses(G120), c -> Order(Representative(c)) > 1),
                          c -> 120 - NrMovedPoints(Representative(c))));
Check(Size(G120) = 47377612800 and maxfix120 <= 64, "120.15 symplectic fixed-point check");

Print("PRIMGRP PROVENANCE AUDIT PASSED: 188 small + 1669 affine + 203 product + 624 residual = 2684 non-giant actions verified.\n");
QUIT;
