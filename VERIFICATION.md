# Version checks and typesetting · 版本校验与排印

## Check the files · 校验文件

Use a checkout at the exact commit being cited. Run the following from the repository root. Compare the root `SHA256SUMS` with the copy at that commit before relying on its ten entries. The manifest excludes itself.

请在所引提交的仓库根目录下运行。先将 `SHA256SUMS` 与该提交中的原件核对，再据此检查其余十件文件。指纹能核对文件版本，数学论证需另行审读。

With GNU coreutils, run `sha256sum -c SHA256SUMS`. For PowerShell or a POSIX shell, the following equivalent check uses only Python 3.10+ and its standard library. Substitute `python3` if necessary.

~~~sh
python -I -B -X utf8 -c "from pathlib import Path; from hashlib import sha256; rows=[line.split('  ',1) for line in Path('SHA256SUMS').read_text(encoding='utf-8').splitlines()]; bad=[f for h,f in rows if sha256(Path(f).read_bytes()).hexdigest()!=h]; print(len(rows),'entries, mismatches',bad); raise SystemExit(int(bool(bad) or len({f for h,f in rows})!=10 or len(rows)!=10))"
~~~

Expect `10 entries, mismatches []` and exit status 0. 缺件、文件指纹或条目数异常时，命令会以非零状态退出。

## Rebuild the PDFs · 重建 PDF

Copy [p-ge-7.tex](paper/p-ge-7.tex) and [p-5.tex](paper/p-5.tex) into an empty directory outside the checkout and run the commands there. Each TeX source contains its own bibliography and compiles independently. The reference environment uses Tectonic 0.17.0+20260731 on Windows with cached bundle v33, xeCJK, Fandol, Computer Modern and AMS fonts. The `-C` option requires all resources to be cached in advance.

请把两份 TeX 源码复制到仓库外的空目录，在该目录中运行以下命令，以免覆盖原 PDF。两份源码可单独编译，均内含引文与书目。请预先备齐上述引擎、缓存和字体。构建时间戳固定用于复现。

### PowerShell

~~~powershell
$env:SOURCE_DATE_EPOCH='1797120000'
$env:TECTONIC_UNTRUSTED_MODE='1'
tectonic -C --untrusted -Z deterministic-mode p-ge-7.tex
if ($LASTEXITCODE -ne 0) { throw 'p-ge-7.tex failed' }
tectonic -C --untrusted -Z deterministic-mode p-5.tex
if ($LASTEXITCODE -ne 0) { throw 'p-5.tex failed' }
Get-FileHash -Algorithm SHA256 -LiteralPath p-ge-7.pdf,p-5.pdf
~~~

### POSIX shell with GNU coreutils

~~~sh
export SOURCE_DATE_EPOCH=1797120000 TECTONIC_UNTRUSTED_MODE=1
tectonic -C --untrusted -Z deterministic-mode p-ge-7.tex &&
tectonic -C --untrusted -Z deterministic-mode p-5.tex &&
sha256sum p-ge-7.pdf p-5.pdf
~~~

Compare the results with the two `paper/*.pdf` entries in `SHA256SUMS`. Different engines, resource bundles or fonts may alter line breaks and file hashes. 复建所得 PDF 可与根清单中的两条 PDF 记录比对。引擎、资源包或字体版本变化可能影响断行及文件指纹。
