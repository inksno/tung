class Tung < Formula
  desc "Dependently typed functional language with checked proofs"
  homepage "https://github.com/inksno/tung"
  url "https://github.com/inksno/tung.git",
      tag: "0.2.0"
  license "LGPL-3.0-or-later"

  head "https://github.com/inksno/tung.git", branch: "main"

  depends_on "cabal-install" => :build
  depends_on "ghc@9.12" => :build

  def fetch
    ENV.prepend_path "PATH", formula_opt_bin("ghc@9.12")

    cd "tongue" do
      system "cabal", "v2-update"
      system "cabal", "v2-build", "exe:tung", "--only-download"
    end
  end

  def install
    ENV.prepend_path "PATH", formula_opt_bin("ghc@9.12")

    # homebrew blocketh the network here. cabal's `--offline` would refuse even
    # the packages `fetch` hath downloaded.
    cd "tongue" do
      system "cabal", "v2-build", "exe:tung", "--jobs=#{ENV.make_jobs}"
      bin.install Utils.safe_popen_read("cabal", "list-bin", "exe:tung").strip
    end
  end

  test do
    source = "let identity: [@α: *; a: α; α] ^ a\n"
    assert_equal "tung #{version}", shell_output("#{bin}/tung --version").strip
    assert_equal "type ok", pipe_output("#{bin}/tung --check-stdin", source).strip
  end
end
