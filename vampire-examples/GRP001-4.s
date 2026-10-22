% Running in auto input_syntax mode. Trying TPTP
% Refutation found. Thanks to Tanya!
% SZS status Unsatisfiable for GRP001-1
% SZS output start Proof for GRP001-1
fof(f219,plain,(
  $false),
  inference(trivial_inequality_removal,[],[f218])).
fof(f218,plain,(
  c != c),
  inference(forward_demodulation,[],[f213,f4])).
fof(f4,axiom,(
  multiply(a,b) = c),
  file('GRP001-1.p',a_times_b_is_c)).
fof(f213,plain,(
  multiply(a,b) != c),
  inference(superposition,[],[f5,f124])).
fof(f124,plain,(
  ( ! [X0,X1] : (multiply(X0,X1) = multiply(X1,X0)) )),
  inference(superposition,[],[f13,f72])).
fof(f72,plain,(
  ( ! [X0,X1] : (multiply(X1,multiply(X0,X1)) = X0) )),
  inference(forward_demodulation,[],[f61,f15])).
fof(f15,plain,(
  ( ! [X0] : (multiply(X0,identity) = X0) )),
  inference(superposition,[],[f13,f3])).
fof(f3,axiom,(
  ( ! [X0] : (identity = multiply(X0,X0)) )),
  file('GRP001-1.p',squareness)).
fof(f61,plain,(
  ( ! [X0,X1] : (multiply(X1,multiply(X0,X1)) = multiply(X0,identity)) )),
  inference(superposition,[],[f13,f11])).
fof(f11,plain,(
  ( ! [X0,X1] : (identity = multiply(X0,multiply(X1,multiply(X0,X1)))) )),
  inference(superposition,[],[f3,f1])).
fof(f1,axiom,(
  ( ! [X2,X0,X1] : (multiply(multiply(X0,X1),X2) = multiply(X0,multiply(X1,X2))) )),
  file('GRP001-1.p',associativity)).
fof(f13,plain,(
  ( ! [X0,X1] : (multiply(X0,multiply(X0,X1)) = X1) )),
  inference(forward_demodulation,[],[f6,f2])).
fof(f2,axiom,(
  ( ! [X0] : (multiply(identity,X0) = X0) )),
  file('GRP001-1.p',left_identity)).
fof(f6,plain,(
  ( ! [X0,X1] : (multiply(X0,multiply(X0,X1)) = multiply(identity,X1)) )),
  inference(superposition,[],[f1,f3])).
fof(f5,negated_conjecture,(
  c != multiply(b,a)),
  file('GRP001-1.p',prove_b_times_a_is_c)).
% SZS output end Proof for GRP001-1
% ------------------------------
% Version: Vampire 4.9 (Release build, commit 4e701243b on 2025-07-14 16:14:39 +0200)
% Termination reason: Refutation

% Time elapsed: 0.043 s
% Peak memory usage: 9 MB
% Instructions burned: 108 (million)
% ------------------------------
% ------------------------------
